import BuyAtBulkTight.Solver.ExecutableActiveGraphLayout
import BuyAtBulkTight.Solver.ExecutableGraphRecovery

set_option autoImplicit false

/-!
# From compact first-flow cells to the actual recovered potential

The fixed procedure builds the auxiliary graph from the supplied original
arc records and first-flow array, then constructs its complete canonical
input, runs the same solver, decodes its output and traverses that array.
Every stage shares one memory. `Budget` contains only concrete word/address
inequalities and cost magnitudes; it supplies no solver or optimality fact.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableResidualRecovery

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableMinCostFlow ExecutableRecoveredArrayLabels ExecutableRecordRecovery

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (flow : A → ℤ)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

/-- Arithmetic prerequisites for the second call at the actual heap. -/
structure Budget (w C heap : ℕ) : Prop where
  graphWords : ∀ value ∈ (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords, value < 2 ^ w
  inputSpace : heap + (ExecutableRecoveryRecordBuilder.recordWords N (fun a => (flow a : ℝ))).length +
    (inputInstance N (fun a => (flow a : ℝ))).encode.length < 2 ^ w
  bitWord : (inputInstance N (fun a => (flow a : ℝ))).bitLength < 2 ^ w
  baseWord : 2 ^ (inputInstance N (fun a => (flow a : ℝ))).limbWidth < 2 ^ w
  costs : ∀ a, (N.cost a).natAbs ≤ C
  labelBudget : ((N.recoveryGraph (fun a => (flow a : ℝ))).m + 1) * C < 2 ^ w
  simulatorBudget : heap + (ExecutableRecoveryRecordBuilder.recordWords N (fun a => (flow a : ℝ))).length +
    (inputInstance N (fun a => (flow a : ℝ))).encode.length +
    2 ^ (wordSize solver.wordConstant (inputInstance N (fun a => (flow a : ℝ))).encode + 1) + 2 ≤ 2 ^ w
  space : (execution solver coins N (fun a => (flow a : ℝ))).guestEnd
      (heap + (ExecutableRecoveryRecordBuilder.recordWords N (fun a => (flow a : ℝ))).length +
        (inputInstance N (fun a => (flow a : ℝ))).encode.length) +
    outputBound N (fun a => (flow a : ℝ)) + (N.recoveryGraph (fun a => (flow a : ℝ))).m + 5 +
    5 * (N.recoveryGraph (fun a => (flow a : ℝ))).n + 6 * (N.recoveryGraph (fun a => (flow a : ℝ))).m < 2 ^ w
  smallWords : 8 < 2 ^ w

theorem Budget.pre {w C graph heap : ℕ} {mem : ℕ → ℕ}
    (budget : Budget N flow solver coins w C heap)
    (graphAt : ListAt mem graph (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords)
    (before : graph + (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords.length ≤ heap)
    (zero : ZeroFrom mem heap) :
    (ExecutableGraphRecovery.contract N (fun a => (flow a : ℝ)) solver coins w C).pre [graph, heap] mem :=
  ⟨graph, heap, rfl, graphAt, before, zero, budget.graphWords, budget.inputSpace,
    budget.bitWord, budget.baseWord, budget.costs, budget.labelBudget, budget.simulatorBudget,
    budget.space, budget.smallWords⟩

/-- Arguments `[originalGraph, firstFlowArray, heap]`. -/
def body (builder recovery : ℕ) : Stmt :=
  .call 3 builder [.reg 0, .reg 1, .reg 2] ;;
  .call 4 recovery [.reg 2, .reg 3] ;;
  .ret (.reg 4)

def recoveryBase (b : ℕ) : ℕ := b + 1 + (ExecutableActiveGraph.module (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (recoveryBase b) ::
    (ExecutableActiveGraph.module (b + 1) ++ ExecutableGraphRecovery.module solver (recoveryBase b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

def contract (w C : ℕ) : Contract where
  pre args mem :=
    (ExecutableActiveGraph.contract w N.toInstance.n (ExecutableActiveGraphLayout.items N flow)).pre args mem ∧
    ZeroFrom mem (args.getD 2 0) ∧ Budget N flow solver coins w C
      (args.getD 2 0 + (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords.length)
  post args mem returned mem' :=
    let raw := fun a => (flow a : ℝ)
    let start := (execution solver coins N raw).outputBase
      (args.getD 2 0 + (N.recoveryGraph raw).solverWords.length +
        (ExecutableRecoveryRecordBuilder.recordWords N raw).length + (inputInstance N raw).encode.length)
    labelNodes (N.recoveryGraph raw).n (start + (N.recoveryGraph raw).m) ≤ returned ∧
    returned ≤ labelNodes (N.recoveryGraph raw).n (start + (N.recoveryGraph raw).m) + 6 * (N.recoveryGraph raw).m ∧
    SignedTableAt mem' (labelLabels (start + (N.recoveryGraph raw).m))
      (fun v : Fin N.toInstance.n =>
        N.recoveredPotential raw (routingResult solver coins N raw).flow (N.vertexEquiv.symm v)) ∧
    ListAt mem' start (execution solver coins N raw).values ∧ ZeroFrom mem' returned ∧
    ∀ address < args.getD 2 0, mem' address = mem address
  cost _ _ :=
    (ExecutableActiveGraph.contract w N.toInstance.n (ExecutableActiveGraphLayout.items N flow)).cost [] (fun _ => 0) +
    (ExecutableGraphRecovery.contract N (fun a => (flow a : ℝ)) solver coins w C).cost [] (fun _ => 0) + 50

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (C : ℕ) :
    MeetsContract w host b (contract N flow solver coins w C) := by
  have builderCall := ExecutableActiveGraph.meetsContract (w := w)
    (hasAt_append_left (hasAt_tail installed)) N.toInstance.n (ExecutableActiveGraphLayout.items N flow)
  have recoveryCall := ExecutableGraphRecovery.meetsContract N (fun a => (flow a : ℝ)) solver coins
    (w := w) (hasAt_append_right (hasAt_tail installed)) C
  let raw := fun a => (flow a : ℝ)
  let J := N.recoveryGraph raw
  let R := ExecutableRecoveryRecordBuilder.recordWords N raw
  let I := inputInstance N raw
  let X := execution solver coins N raw
  have same := ExecutableActiveGraphLayout.output_words N flow zeroLower feasible
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨builderPre, zero, budget⟩ := pre
  obtain ⟨graph, firstArray, heap, args_eq, rest⟩ := builderPre
  subst args
  have builderPre : (ExecutableActiveGraph.contract w N.toInstance.n
      (ExecutableActiveGraphLayout.items N flow)).pre [graph, firstArray, heap] mem :=
    ⟨graph, firstArray, heap, rfl, rest⟩
  change ZeroFrom mem heap at zero
  change Budget N flow solver coins w C (heap + J.solverWords.length) at budget
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have firstArrayWord : firstArray < 2 ^ w := words firstArray (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have graphEndWord : heap + J.solverWords.length < 2 ^ w := by
    have bound := budget.inputSpace
    change heap + J.solverWords.length + R.length + I.encode.length < 2 ^ w at bound
    omega
  apply runs_start_le
  unfold body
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
    (by eval_expr) (by wram_words) (Budget.pre N flow solver coins budget graphAt le_rfl graphZero) ?_
  intro returned finalMemory finalPos post
  change labelNodes J.n (X.outputBase (heap + J.solverWords.length + R.length + I.encode.length) + J.m) ≤ returned ∧
    returned ≤ labelNodes J.n (X.outputBase (heap + J.solverWords.length + R.length + I.encode.length) + J.m) + 6 * J.m ∧
    SignedTableAt finalMemory (labelLabels (X.outputBase (heap + J.solverWords.length + R.length + I.encode.length) + J.m))
      (fun v : Fin N.toInstance.n => N.recoveredPotential raw (routingResult solver coins N raw).flow (N.vertexEquiv.symm v)) ∧
    ListAt finalMemory (X.outputBase (heap + J.solverWords.length + R.length + I.encode.length)) X.values ∧
    ZeroFrom finalMemory returned ∧
    (∀ address < heap + J.solverWords.length, finalMemory address = graphMemory address) at post
  obtain ⟨lower, upper, table, vector, fresh, frame⟩ := post
  have outputLength : X.output.length ≤ outputBound N raw := output_length_le solver coins N raw
  have returnedWord : returned < 2 ^ w := by
    have space := budget.space
    change X.guestEnd (heap + J.solverWords.length + R.length + I.encode.length) + outputBound N raw +
      J.m + 5 + 5 * J.n + 6 * J.m < 2 ^ w at space
    dsimp only [labelNodes, ExecutableEncodedArrayCall.Execution.outputBase] at upper
    omega
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨lower, upper, table, vector, fresh, ?_⟩
    intro address below
    change address < heap at below
    exact (frame address (by omega)).trans (graphFrame address (Or.inl below))
  · simp only [contract, ExecutableActiveGraph.contract, ExecutableGraphRecovery.contract,
      Expr.size_reg, argsSize_cons, argsSize_nil]
    omega

theorem program_meetsContract (w C : ℕ) (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) :
    MeetsContract w (program solver) 0 (contract N flow solver coins w C) :=
  meetsContract N flow solver coins (hasAt_self (module solver 0)) zeroLower feasible C

end BuyAtBulkTight.Solver.ExecutableResidualRecovery

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

open WordRAM MinCostFlow.Scaling.Machine
open ExecutableRecoveredArrayLabels ExecutableRecordRecovery

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

/-- The auxiliary builder consumes the same native numeric order that the
first machine-output decoder actually writes. -/
theorem first_flow_words (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let N := splitNetwork G M x buying rental s t
    ExecutableActiveArcArray.flowWords (ExecutableActiveGraphLayout.items N result.first.flow) =
      ExecutableOutputFlow.flowValues (perturbedSplitNetwork G M x buying rental s t) result.first.flow := by
  dsimp only
  rw [ExecutableActiveGraphLayout.flow_words]
  unfold ExecutableOutputFlow.flowValues
  apply List.ext_getElem
  · simp only [List.length_ofFn, FiniteNetwork.toInstance_m]
  · intro i first second
    simp only [List.getElem_ofFn]
    rfl

/-- Starting with the exact first-flow array, the graph builder and second
call produce this same two-call result's recovered potential. -/
theorem residual_machine_contract (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls w C : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let N := splitNetwork G M x buying rental s t
    let raw := fun a => (result.first.flow a : ℝ)
    let certified := ExecutableResidualRecovery.contract N result.first.flow solver coins w C
    MeetsContract w (ExecutableResidualRecovery.program solver) 0
      { pre := certified.pre
        post := fun args mem returned mem' => certified.post args mem returned mem' ∧
          SignedTableAt mem'
            (labelLabels ((execution solver coins N raw).outputBase
              (args.getD 2 0 + (N.recoveryGraph raw).solverWords.length +
                (ExecutableRecoveryRecordBuilder.recordWords N raw).length + (inputInstance N raw).encode.length) +
                  (N.recoveryGraph raw).m))
            (fun v : Fin N.toInstance.n => result.potential (N.vertexEquiv.symm v))
        cost := certified.cost } := by
  dsimp only
  let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
  let N := splitNetwork G M x buying rental s t
  let raw := fun a => (result.first.flow a : ℝ)
  have original := ExecutableResidualRecovery.program_meetsContract N result.first.flow solver coins w C
    (fun _ => rfl) result.first.optimal.1
  have sameRouting := runWithState_routing_eq G solver coins hM x hx grid buying rental path calls
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ⟨post, ?_⟩, bound⟩
  change SignedTableAt finalState.mem
    (labelLabels ((execution solver coins N raw).outputBase
      (args.getD 2 0 + (N.recoveryGraph raw).solverWords.length +
        (ExecutableRecoveryRecordBuilder.recordWords N raw).length + (inputInstance N raw).encode.length) +
          (N.recoveryGraph raw).m))
    (fun v : Fin N.toInstance.n => N.recoveredPotential raw result.second.flow (N.vertexEquiv.symm v))
  change result.second = routingResult solver coins N raw at sameRouting
  rw [sameRouting]
  exact post.2.2.1

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.ExecutableResidualRecovery.meetsContract
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.residual_machine_contract
