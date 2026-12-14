import BuyAtBulkTight.Solver.OneRequestExecution
import BuyAtBulkTight.Solver.ExecutableFinMinCostFlow

set_option autoImplicit false

/-!
# Two actual MCF outputs with native-order auxiliary recovery

The first call uses the original split-network encoding. The second call
uses the direct ordered encoding of the constructed auxiliary Fin network.
Both returned vectors are decoded from executions of the same fixed solver
program. The resulting value has the existing `OneRequestExecution.Result`
type, so all raw-flow duality, throughput, path-refinement, and exact masked
price theorems apply to these same returned vectors.

The solver record is a proved machine interface. A final closed caller must
instantiate it with the explicit upstream program and its proved execution
theorem. No time bound for graph/input construction is asserted here.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

open WordRAM MinCostFlow ExecutableMinCostFlow

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

def invokeNumbered (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool) {n m : ℕ}
    (N : FiniteNetwork (Fin n) (Fin m)) (feasible : ∃ flow, N.Feasible flow) :
    StateM ℕ N.IntegralFlowResult :=
  fun calls => (ExecutableFinMinCostFlow.result solver N coins feasible, calls + 1)

def runWithState (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) :
    StateM ℕ (Result G M x buying rental s t) := do
  let first ← invokeIntegral (solver.integralMethod coins)
    (perturbedSplitNetwork G M x buying rental s t)
    ⟨liftedFlow G M x (UnitFlow.dirac path),
      liftedFlow_feasible G hM x hx grid buying rental _⟩
  let N := splitNetwork G M x buying rental s t
  let raw := fun a => (first.flow a : ℝ)
  let second ← invokeNumbered solver coins (N.recoveryNetwork raw)
    ⟨_, (N.recoveryResidual raw).shortestRoutingNetwork_start_feasible⟩
  return ⟨first, second⟩

def run (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) :
    Result G M x buying rental s t :=
  (runWithState G solver coins hM x hx grid buying rental path 0).1

theorem runWithState_calls (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls : ℕ) :
    (runWithState G solver coins hM x hx grid buying rental path calls).2 = calls + 2 := rfl

/-- Both identified execution outputs are the two vectors stored in this
same result. The second input is computed from the returned first vector. -/
theorem runWithState_outputs (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let first := perturbedSplitNetwork G M x buying rental s t
    let second := (splitNetwork G M x buying rental s t).recoveryNetwork
      (fun a => (result.first.flow a : ℝ))
    let secondInput := ExecutableFinNetworkEncoding.toInstance second
    RunsTo (wordSize solver.wordConstant first.toInstance.encode) solver.program
      first.toInstance.encode coins (solver.execution first coins).output (solver.execution first coins).cost ∧
    (solver.execution first coins).output = 1 :: (List.finRange first.toInstance.m).flatMap
      (fun e => encodeInt first.toInstance.limbWidth (first.encodeFlow result.first.flow e)) ∧
    RunsTo (wordSize solver.wordConstant secondInput.encode) solver.program secondInput.encode coins
      (ExecutableFinMinCostFlow.answer solver second coins).output
      (ExecutableFinMinCostFlow.answer solver second coins).cost ∧
    (ExecutableFinMinCostFlow.answer solver second coins).output =
      1 :: (List.finRange secondInput.m).flatMap
        (fun e => encodeInt secondInput.limbWidth
          (ExecutableFinNetworkEncoding.encodeFlow second result.second.flow e)) := by
  dsimp only
  let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
  let first := perturbedSplitNetwork G M x buying rental s t
  let second := (splitNetwork G M x buying rental s t).recoveryNetwork
    (fun a => (result.first.flow a : ℝ))
  exact ⟨(solver.execution first coins).execution,
    solver.integralMethod_output first coins ⟨_, result.first.optimal.1⟩,
    (ExecutableFinMinCostFlow.answer solver second coins).execution,
    ExecutableFinMinCostFlow.result_output solver second coins ⟨_, result.second.optimal.1⟩⟩

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.runWithState_outputs
