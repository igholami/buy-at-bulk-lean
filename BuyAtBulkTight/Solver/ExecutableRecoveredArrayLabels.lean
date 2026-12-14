import BuyAtBulkTight.Solver.ExecutableArrayLabels
import BuyAtBulkTight.Solver.ExecutableFinOutputArray
import BuyAtBulkTight.Solver.ExecutablePotentialRecovery
import BuyAtBulkTight.Solver.OneRequestExecutionNative

set_option autoImplicit false

/-!
# The second machine output becomes the actual recovered potential

The auxiliary network is encoded in its native Fin order. The fixed host
procedure calls the MCF program, decodes that very output into a contiguous
arc array, and invokes the upstream label traversal on the same memory.
Its signed table is the potential of that exact returned routing vector.

The precondition still requires the encoded MCF input and the five-word
graph records to have been constructed. Their construction is not charged
by this contract. The MCF execution, output decoding, and traversal are.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableRecoveredArrayLabels

open WordRAM MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableMinCostFlow ExecutableNetworkBounds

variable (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (f : A → ℝ)

theorem recoverySeed : ∃ flow, (N.recoveryNetwork f).Feasible flow :=
  ⟨_, (N.recoveryResidual f).shortestRoutingNetwork_start_feasible⟩

def routingResult : (N.recoveryNetwork f).IntegralFlowResult :=
  ExecutableFinMinCostFlow.result solver (N.recoveryNetwork f) coins (recoverySeed N f)

def execution : ExecutableEncodedArrayCall.Execution solver coins :=
  ExecutableFinMinCostFlow.arrayExecution solver (N.recoveryNetwork f) coins
    (recoverySeed N f) (fun _ => rfl)

def outputBound : ℕ :=
  1 + (N.recoveryGraph f).m * integerWords (N.recoveryGraph f).n

theorem output_length_le : (execution solver coins N f).output.length ≤ outputBound N f := by
  apply ExecutableFinMinCostFlow.native_output_length_le
  intro e
  change ((N.recoveryGraph f).capacity e : ℤ).natAbs ≤ N.toInstance.n + 1
  simpa only [Int.natAbs_natCast, FiniteNetwork.toInstance_n] using (N.recoveryGraph_bounds f).2.2 e

def contract (w C : ℕ) : Contract where
  pre := (ExecutableArrayLabels.contract (execution solver coins N f)
    (N.recoveryGraph f) (routingResult solver coins N f).flow
    (Fin.last N.toInstance.n) w (outputBound N f) C).pre
  post args mem returned mem' :=
    (ExecutableArrayLabels.contract (execution solver coins N f)
      (N.recoveryGraph f) (routingResult solver coins N f).flow
      (Fin.last N.toInstance.n) w (outputBound N f) C).post args mem returned mem' ∧
    SignedTableAt mem'
      (labelLabels ((execution solver coins N f).outputBase (args.getD 2 0) + (N.recoveryGraph f).m))
      (fun v : Fin N.toInstance.n =>
        N.recoveredPotential f (routingResult solver coins N f).flow (N.vertexEquiv.symm v))
  cost := (ExecutableArrayLabels.contract (execution solver coins N f)
    (N.recoveryGraph f) (routingResult solver coins N f).flow
    (Fin.last N.toInstance.n) w (outputBound N f) C).cost

/-- The same fixed solver/decoder/traversal syntax returns the exact
project potential, without rebuilding memory between its procedure calls. -/
theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (ExecutableArrayLabels.module solver b)) (C : ℕ) :
    MeetsContract w host b (contract solver coins N f w C) := by
  have original := ExecutableArrayLabels.meetsContract (execution solver coins N f)
    (N.recoveryGraph f) (routingResult solver coins N f).flow (Fin.last N.toInstance.n)
    (w := w) installed (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) rfl
    (ExecutableOutputFlow.result_nonnegative (N.recoveryNetwork f)
      (routingResult solver coins N f) (fun _ => rfl)) (outputBound N f) C
    (output_length_le solver coins N f)
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  exact ⟨body, bodyAt, outcome, finalState, cost, run,
    ⟨post, ExecutablePotentialRecovery.table_eq_recoveredPotential N f
      (routingResult solver coins N f).flow post.2.2.1⟩, bound⟩

theorem program_meetsContract (w C : ℕ) :
    MeetsContract w (ExecutableArrayLabels.program solver) 0 (contract solver coins N f w C) :=
  meetsContract solver coins N f (hasAt_self (ExecutableArrayLabels.module solver 0)) C

end BuyAtBulkTight.Solver.ExecutableRecoveredArrayLabels

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

open WordRAM MinCostFlow.Scaling.Machine ExecutableRecoveredArrayLabels

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

/-- The result stored by the native transition is the routing whose actual
encoded output is consumed by the shared-memory procedure. -/
theorem runWithState_routing_eq (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    result.second = routingResult solver coins (splitNetwork G M x buying rental s t)
      (fun a => (result.first.flow a : ℝ)) := rfl

/-- The final signed table is the potential used by the same native
two-call result, including its subsequent exact masked-price expression. -/
theorem potential_machine_contract (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls w C : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let N := splitNetwork G M x buying rental s t
    let raw := fun a => (result.first.flow a : ℝ)
    let certified := contract solver coins N raw w C
    MeetsContract w (ExecutableArrayLabels.program solver) 0
      { pre := certified.pre
        post := fun args mem returned mem' => certified.post args mem returned mem' ∧
          SignedTableAt mem'
            (labelLabels ((execution solver coins N raw).outputBase (args.getD 2 0) +
              (N.recoveryGraph raw).m))
            (fun v : Fin N.toInstance.n => result.potential (N.vertexEquiv.symm v))
        cost := certified.cost } := by
  dsimp only
  let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
  let N := splitNetwork G M x buying rental s t
  let raw := fun a => (result.first.flow a : ℝ)
  have original := program_meetsContract solver coins N raw w C
  have sameRouting := runWithState_routing_eq G solver coins hM x hx grid buying rental path calls
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ⟨post, ?_⟩, bound⟩
  change SignedTableAt finalState.mem
    (labelLabels ((execution solver coins N raw).outputBase (args.getD 2 0) + (N.recoveryGraph raw).m))
    (fun v : Fin N.toInstance.n => N.recoveredPotential raw result.second.flow (N.vertexEquiv.symm v))
  change result.second = routingResult solver coins N raw at sameRouting
  rw [sameRouting]
  exact post.2

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.ExecutableRecoveredArrayLabels.meetsContract
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.potential_machine_contract
