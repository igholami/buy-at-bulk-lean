import BuyAtBulkTight.Solver.ExecutableResidualRecovery
import BuyAtBulkTight.Solver.ExecutableRecoveryOutput

set_option autoImplicit false

/-!
# Compact first-flow recovery with its stored output pointer

The program constructs the residual/source graph and runs the explicit
recovery-output entry. The single trailer cell is allocated and counted;
its value points to the actual labels recovered from the same second flow.
Subsequent price scans can reuse this pointer after the one recovery call.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableResidualOutput

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableMinCostFlow ExecutableRecoveredArrayLabels ExecutableRecordRecovery

def recoveryBase (b : ℕ) : ℕ := b + 1 + (ExecutableActiveGraph.module (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  ExecutableResidualRecovery.body (b + 1) (recoveryBase b) ::
    (ExecutableActiveGraph.module (b + 1) ++ ExecutableRecoveryOutput.module solver (recoveryBase b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (flow : A → ℤ)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

def inputEnd (heap : ℕ) : ℕ :=
  heap + (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords.length +
    (ExecutableRecoveryRecordBuilder.recordWords N (fun a => (flow a : ℝ))).length +
      (inputInstance N (fun a => (flow a : ℝ))).encode.length

def contract (w C : ℕ) : Contract where
  pre args mem := (ExecutableResidualRecovery.contract N flow solver coins w C).pre args mem ∧
    (execution solver coins N (fun a => (flow a : ℝ))).guestEnd (inputEnd N flow (args.getD 2 0)) +
      outputBound N (fun a => (flow a : ℝ)) + (N.recoveryGraph (fun a => (flow a : ℝ))).m + 5 +
      5 * (N.recoveryGraph (fun a => (flow a : ℝ))).n + 6 * (N.recoveryGraph (fun a => (flow a : ℝ))).m + 1 < 2 ^ w
  post args mem returned mem' :=
    let raw := fun a => (flow a : ℝ)
    let start := (execution solver coins N raw).outputBase (inputEnd N flow (args.getD 2 0))
    labelNodes (N.recoveryGraph raw).n (start + (N.recoveryGraph raw).m) + 1 ≤ returned ∧
    returned ≤ labelNodes (N.recoveryGraph raw).n (start + (N.recoveryGraph raw).m) + 6 * (N.recoveryGraph raw).m + 1 ∧
    mem' (returned - 1) = labelLabels (start + (N.recoveryGraph raw).m) ∧
    SignedTableAt mem' (mem' (returned - 1))
      (fun v : Fin N.toInstance.n =>
        N.recoveredPotential raw (routingResult solver coins N raw).flow (N.vertexEquiv.symm v)) ∧
    ListAt mem' start (execution solver coins N raw).values ∧ ZeroFrom mem' returned ∧
    ∀ address < args.getD 2 0, mem' address = mem address
  cost _ _ := (ExecutableResidualRecovery.contract N flow solver coins w C).cost [] (fun _ => 0) + 150

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (C : ℕ) :
    MeetsContract w host b (contract N flow solver coins w C) := by
  have builderCall := ExecutableActiveGraph.meetsContract (w := w)
    (hasAt_append_left (hasAt_tail installed)) N.toInstance.n (ExecutableActiveGraphLayout.items N flow)
  have recoveryCall := ExecutableRecoveryOutput.meetsContract N (fun a => (flow a : ℝ)) solver coins
    (w := w) (hasAt_append_right (hasAt_tail installed)) C
  let raw := fun a => (flow a : ℝ)
  let J := N.recoveryGraph raw
  let R := ExecutableRecoveryRecordBuilder.recordWords N raw
  let I := inputInstance N raw
  let X := execution solver coins N raw
  have same := ExecutableActiveGraphLayout.output_words N flow zeroLower feasible
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨⟨builderPre, zero, budget⟩, trailerSpace⟩ := pre
  obtain ⟨graph, firstArray, heap, args_eq, rest⟩ := builderPre
  subst args
  have builderPre : (ExecutableActiveGraph.contract w N.toInstance.n
      (ExecutableActiveGraphLayout.items N flow)).pre [graph, firstArray, heap] mem :=
    ⟨graph, firstArray, heap, rfl, rest⟩
  change ZeroFrom mem heap at zero
  change ExecutableResidualRecovery.Budget N flow solver coins w C (heap + J.solverWords.length) at budget
  change X.guestEnd (heap + J.solverWords.length + R.length + I.encode.length) + outputBound N raw +
    J.m + 5 + 5 * J.n + 6 * J.m + 1 < 2 ^ w at trailerSpace
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have firstArrayWord : firstArray < 2 ^ w := words firstArray (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have graphEndWord : heap + J.solverWords.length < 2 ^ w := by
    have bound := budget.inputSpace
    change heap + J.solverWords.length + R.length + I.encode.length < 2 ^ w at bound
    omega
  apply runs_start_le
  unfold ExecutableResidualRecovery.body
  refine runs_seq_call_le builderCall (vs := [graph, firstArray, heap])
    (by eval_expr) (by wram_words) builderPre ?_
  intro graphEnd graphMemory graphPos graphPost
  change graphEnd = heap + (ExecutableActiveGraph.outputWords N.toInstance.n (ExecutableActiveGraphLayout.items N flow)).length ∧
    ListAt graphMemory heap (ExecutableActiveGraph.outputWords N.toInstance.n (ExecutableActiveGraphLayout.items N flow)) ∧
    (∀ address, address < heap ∨ heap + (ExecutableActiveGraph.outputWords N.toInstance.n (ExecutableActiveGraphLayout.items N flow)).length ≤ address →
      graphMemory address = mem address) at graphPost
  rw [same] at graphPost
  change graphEnd = heap + J.solverWords.length ∧ ListAt graphMemory heap J.solverWords ∧
    (∀ address, address < heap ∨ heap + J.solverWords.length ≤ address → graphMemory address = mem address) at graphPost
  obtain ⟨graphEnd_eq, graphAt, graphFrame⟩ := graphPost
  subst graphEnd
  have graphZero : ZeroFrom graphMemory (heap + J.solverWords.length) := by
    intro address after
    rw [graphFrame address (Or.inr after)]
    exact zero address (by omega)
  refine runs_seq_call_le recoveryCall (vs := [heap, heap + J.solverWords.length])
    (by eval_expr) (by wram_words) ?_ ?_
  · exact ⟨ExecutableResidualRecovery.Budget.pre N flow solver coins budget graphAt le_rfl graphZero,
      trailerSpace⟩
  · intro returned finalMemory finalPos post
    change labelNodes J.n (X.outputBase (heap + J.solverWords.length + R.length + I.encode.length) + J.m) + 1 ≤ returned ∧
      returned ≤ labelNodes J.n (X.outputBase (heap + J.solverWords.length + R.length + I.encode.length) + J.m) + 6 * J.m + 1 ∧
      finalMemory (returned - 1) = labelLabels (X.outputBase (heap + J.solverWords.length + R.length + I.encode.length) + J.m) ∧
      SignedTableAt finalMemory (finalMemory (returned - 1))
        (fun v : Fin N.toInstance.n => N.recoveredPotential raw (routingResult solver coins N raw).flow (N.vertexEquiv.symm v)) ∧
      ListAt finalMemory (X.outputBase (heap + J.solverWords.length + R.length + I.encode.length)) X.values ∧
      ZeroFrom finalMemory returned ∧
      (∀ address < heap + J.solverWords.length, finalMemory address = graphMemory address) at post
    obtain ⟨lower, upper, pointer, table, vector, fresh, frame⟩ := post
    have outputLength : X.output.length ≤ outputBound N raw := output_length_le solver coins N raw
    have returnedWord : returned < 2 ^ w := by
      dsimp only [labelNodes, ExecutableEncodedArrayCall.Execution.outputBase] at upper
      omega
    refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
    · refine ⟨lower, upper, pointer, table, vector, fresh, ?_⟩
      intro address below
      change address < heap at below
      exact (frame address (by omega)).trans (graphFrame address (Or.inl below))
    · simp only [contract, ExecutableResidualRecovery.contract, ExecutableActiveGraph.contract,
        ExecutableRecoveryOutput.contract, ExecutableGraphRecovery.contract,
        Expr.size_reg, argsSize_cons, argsSize_nil]
      omega

theorem program_meetsContract (w C : ℕ) (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) :
    MeetsContract w (program solver) 0 (contract N flow solver coins w C) :=
  meetsContract N flow solver coins (hasAt_self (module solver 0)) zeroLower feasible C

end BuyAtBulkTight.Solver.ExecutableResidualOutput

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

open WordRAM MinCostFlow.Scaling.Machine

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance residualOutputDecEq : DecidableEq V := Classical.decEq _
local instance residualOutputDecRel : DecidableRel G.Adj := Classical.decRel _

/-- The pointer actually stored in the trailer addresses this same
two-call result's potential table. -/
theorem residual_output_contract (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls w C : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let N := splitNetwork G M x buying rental s t
    let certified := ExecutableResidualOutput.contract N result.first.flow solver coins w C
    MeetsContract w (ExecutableResidualOutput.program solver) 0
      { pre := certified.pre
        post := fun args mem returned mem' => certified.post args mem returned mem' ∧
          SignedTableAt mem' (mem' (returned - 1))
            (fun v : Fin N.toInstance.n => result.potential (N.vertexEquiv.symm v))
        cost := certified.cost } := by
  dsimp only
  let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
  let N := splitNetwork G M x buying rental s t
  let raw := fun a => (result.first.flow a : ℝ)
  have original := ExecutableResidualOutput.program_meetsContract N result.first.flow solver coins w C
    (fun _ => rfl) result.first.optimal.1
  have sameRouting := runWithState_routing_eq G solver coins hM x hx grid buying rental path calls
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ⟨post, ?_⟩, bound⟩
  change SignedTableAt finalState.mem (finalState.mem (outcome.value - 1))
    (fun v : Fin N.toInstance.n => N.recoveredPotential raw result.second.flow (N.vertexEquiv.symm v))
  change result.second = ExecutableRecoveredArrayLabels.routingResult solver coins N raw at sameRouting
  rw [sameRouting]
  exact post.2.2.2.1

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.ExecutableResidualOutput.meetsContract
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.residual_output_contract
