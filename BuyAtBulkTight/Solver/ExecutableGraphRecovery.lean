import BuyAtBulkTight.Solver.ExecutableRecoveryRecordBuilder

set_option autoImplicit false

/-!
# From the auxiliary graph layout to its actual recovered labels

The program builds every native MCF field record from the auxiliary graph,
computes the canonical encoding, invokes the fixed solver, decodes its exact
output, and traverses that same arc array in the same memory. The input
graph construction and the final masked-price arithmetic remain separate.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableGraphRecovery

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableInputLayout ExecutableGraphRecords ExecutableRecoveryFields
open ExecutableRecoveredArrayLabels ExecutableMinCostFlow ExecutableRecordRecovery

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (f : A → ℝ)

theorem token_values_fit {w : ℕ}
    (smallWords : 1 < 2 ^ w)
    (graphWords : ∀ value ∈ (N.recoveryGraph f).solverWords, value < 2 ^ w) :
    ∀ token ∈ instanceTokens (inputInstance N f), token.value.natAbs < 2 ^ w := by
  let J := N.recoveryGraph f
  change ∀ value ∈ J.solverWords, value < 2 ^ w at graphWords
  have vertexWord : J.n < 2 ^ w := graphWords J.n (by rw [solverWords_eq]; simp)
  have arcWord : J.m < 2 ^ w := graphWords J.m (by rw [solverWords_eq]; simp)
  have oldWord : N.toInstance.n < 2 ^ w := by change N.toInstance.n + 1 < 2 ^ w at vertexWord; omega
  have arcWords (arc : ArcRecord) (member : arc ∈ graphArcs J) :
      ∀ value ∈ arc.words, value < 2 ^ w := by
    intro value inArc
    apply graphWords value
    rw [solverWords_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨arc, member, inArc⟩))
  intro token member
  rw [native_fields] at member
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with ((rfl | rfl) | inArc) | (inOld | rfl)
  · simpa only [Token.value, Int.natAbs_natCast] using vertexWord
  · simpa only [Token.value, Int.natAbs_natCast] using arcWord
  · obtain ⟨arc, arcMember, fieldMember⟩ := List.mem_flatMap.mp inArc
    have fits := arcWords arc arcMember
    simp only [ArcRecord.fields, ExecutableEdgeRecords.edgeFields,
      List.mem_cons, List.not_mem_nil, or_false] at fieldMember
    rcases fieldMember with rfl | rfl | rfl | rfl | rfl
    · simpa only [Token.value, Int.natAbs_natCast] using
        fits arc.tail (by simp [ArcRecord.words, ExecutableEdgeRecords.edgeWords])
    · simpa only [Token.value, Int.natAbs_natCast] using
        fits arc.head (by simp [ArcRecord.words, ExecutableEdgeRecords.edgeWords])
    · change (0 : ℤ).natAbs < 2 ^ w
      simpa only [Int.natAbs_zero] using (by omega : 0 < 2 ^ w)
    · simpa only [Token.value, Int.natAbs_natCast] using
        fits arc.capacity (by simp [ArcRecord.words, ExecutableEdgeRecords.edgeWords])
    · exact fits arc.cost.natAbs (by simp [ArcRecord.words, ExecutableEdgeRecords.edgeWords])
  · have same : token = Token.integer (-1) := (List.mem_replicate.mp inOld).2
    subst token
    simpa only [Token.value, Int.natAbs_neg, Int.natAbs_one] using smallWords
  · simpa only [Token.value, Int.natAbs_natCast] using oldWord

theorem field_count :
    (instanceTokens (inputInstance N f)).length = 2 + 5 * (N.recoveryGraph f).m + (N.recoveryGraph f).n := by
  rw [instance_tokens_length, (ExecutableFinNetworkEncoding.valid (N.recoveryNetwork f)).2,
    ExecutableFinNetworkEncoding.toInstance_m]
  rfl

/-- Arguments `[graph, heap]`. -/
def body (builder recovery : ℕ) : Stmt :=
  .assign 2 (.load (.reg 0)) ;;
  .assign 3 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .call 4 builder [.reg 0, .reg 1] ;;
  .call 5 recovery [.reg 1,
    .bin .add (.bin .add (.const 2) (.bin .mul (.const 5) (.reg 3))) (.reg 2),
    .reg 4, .reg 0, .reg 3, .bin .sub (.reg 2) (.const 1)] ;;
  .ret (.reg 5)

def recoveryBase (b : ℕ) : ℕ := b + 1 + (ExecutableRecoveryRecordBuilder.module (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (recoveryBase b) ::
    (ExecutableRecoveryRecordBuilder.module (b + 1) ++
      ExecutableRecordRecovery.module solver (recoveryBase b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

def contract (w C : ℕ) : Contract where
  pre args mem := ∃ graph heap, args = [graph, heap] ∧
    ListAt mem graph (N.recoveryGraph f).solverWords ∧
    graph + (N.recoveryGraph f).solverWords.length ≤ heap ∧ ZeroFrom mem heap ∧
    (∀ value ∈ (N.recoveryGraph f).solverWords, value < 2 ^ w) ∧
    heap + (ExecutableRecoveryRecordBuilder.recordWords N f).length +
      (inputInstance N f).encode.length < 2 ^ w ∧
    (inputInstance N f).bitLength < 2 ^ w ∧ 2 ^ (inputInstance N f).limbWidth < 2 ^ w ∧
    (∀ a, (N.cost a).natAbs ≤ C) ∧ ((N.recoveryGraph f).m + 1) * C < 2 ^ w ∧
    heap + (ExecutableRecoveryRecordBuilder.recordWords N f).length + (inputInstance N f).encode.length +
      2 ^ (wordSize solver.wordConstant (inputInstance N f).encode + 1) + 2 ≤ 2 ^ w ∧
    (execution solver coins N f).guestEnd
        (heap + (ExecutableRecoveryRecordBuilder.recordWords N f).length + (inputInstance N f).encode.length) +
      outputBound N f + (N.recoveryGraph f).m + 5 +
      5 * (N.recoveryGraph f).n + 6 * (N.recoveryGraph f).m < 2 ^ w ∧ 8 < 2 ^ w
  post args mem returned mem' :=
    let start := (execution solver coins N f).outputBase
      (args.getD 1 0 + (ExecutableRecoveryRecordBuilder.recordWords N f).length + (inputInstance N f).encode.length)
    labelNodes (N.recoveryGraph f).n (start + (N.recoveryGraph f).m) ≤ returned ∧
    returned ≤ labelNodes (N.recoveryGraph f).n (start + (N.recoveryGraph f).m) + 6 * (N.recoveryGraph f).m ∧
    SignedTableAt mem' (labelLabels (start + (N.recoveryGraph f).m))
      (fun v : Fin N.toInstance.n =>
        N.recoveredPotential f (routingResult solver coins N f).flow (N.vertexEquiv.symm v)) ∧
    ListAt mem' start (execution solver coins N f).values ∧ ZeroFrom mem' returned ∧
    ∀ address < args.getD 1 0, mem' address = mem address
  cost _ _ := 450 * (N.recoveryGraph f).m + 80 * N.toInstance.n + 500 +
    (ExecutableRecordRecovery.contract solver coins N f w C).cost [] (fun _ => 0)

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (C : ℕ) :
    MeetsContract w host b (contract N f solver coins w C) := by
  have builderInstalled := hasAt_append_left (hasAt_tail installed)
  have recoveryInstalled : host.HasAt (recoveryBase b) (ExecutableRecordRecovery.module solver (recoveryBase b)) :=
    hasAt_append_right (hasAt_tail installed)
  have builderCall := ExecutableRecoveryRecordBuilder.meetsContract N f (w := w) builderInstalled
  have recoveryCall := ExecutableRecordRecovery.meetsContract solver coins N f (w := w) recoveryInstalled C
  let J := N.recoveryGraph f
  let I := inputInstance N f
  let R := ExecutableRecoveryRecordBuilder.recordWords N f
  let X := execution solver coins N f
  have count := field_count N f
  change (instanceTokens I).length = 2 + 5 * J.m + J.n at count
  have recordLength : R.length = 3 * (instanceTokens I).length := records_length _
  have oldCount : J.n - 1 = N.toInstance.n := Nat.add_sub_cancel _ _
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨graph, heap, rfl, graphAt, before, zero, graphWords, inputSpace,
    bitWord, baseWord, costs, labelBudget, simulatorBudget, space, smallWords⟩ := pre
  change ListAt mem graph J.solverWords at graphAt
  change graph + J.solverWords.length ≤ heap at before
  change ∀ value ∈ J.solverWords, value < 2 ^ w at graphWords
  change heap + R.length + I.encode.length < 2 ^ w at inputSpace
  change X.guestEnd (heap + R.length + I.encode.length) + outputBound N f + J.m + 5 +
    5 * J.n + 6 * J.m < 2 ^ w at space
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have vertexWord : J.n < 2 ^ w := graphWords J.n (by rw [solverWords_eq]; simp)
  have arcWord : J.m < 2 ^ w := graphWords J.m (by rw [solverWords_eq]; simp)
  have graphHeadWord : graph + 1 < 2 ^ w := by
    have length := J.solverWords_length
    omega
  have countWord : (instanceTokens I).length < 2 ^ w := by omega
  have countExprWord : 2 + 5 * J.m + J.n < 2 ^ w := by omega
  have fiveArcWord : 5 * J.m < 2 ^ w := by omega
  have countPartialWord : 2 + 5 * J.m < 2 ^ w := by omega
  have recordEndWord : heap + R.length < 2 ^ w := by omega
  have oldWord : N.toInstance.n < 2 ^ w := by change N.toInstance.n + 1 < 2 ^ w at vertexWord; omega
  have oldCardWord : Fintype.card V < 2 ^ w := oldWord
  have tokenWords := token_values_fit N f (by omega : 1 < 2 ^ w) graphWords
  have headers := graphAt
  rw [solverWords_eq] at headers
  obtain ⟨verticesAt, rest⟩ := listAt_cons.mp headers
  obtain ⟨arcsAt, _⟩ := listAt_cons.mp rest
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := J.n) (by eval_expr) ?_
  refine runs_seq_assign_le (v := J.m) (by eval_expr) ?_
  refine runs_seq_call_le builderCall (vs := [graph, heap]) (by eval_expr) (by wram_words)
    ⟨graph, heap, rfl, graphAt, before, recordEndWord, graphWords, by omega⟩ ?_
  intro recordEnd recordMemory recordPos recordPost
  change recordEnd = heap + R.length ∧ ListAt recordMemory heap R ∧
    (∀ address, address < heap ∨ heap + R.length ≤ address → recordMemory address = mem address) at recordPost
  obtain ⟨recordEnd_eq, recordsAt, recordFrame⟩ := recordPost
  subst recordEnd
  have graphAt' : ListAt recordMemory graph J.solverWords :=
    graphAt.of_agree_below before (fun address below => recordFrame address (Or.inl below))
  have recordsZero : ZeroFrom recordMemory (heap + R.length) := by
    intro address after
    rw [recordFrame address (Or.inr after)]
    exact zero address (by omega)
  refine runs_seq_call_le recoveryCall
    (vs := [heap, (instanceTokens I).length, heap + R.length, graph, J.m, N.toInstance.n])
    (by rw [count]; eval_expr <;> simp [Expr.eval, BinOp.eval, startState,
      oldCount, oldCardWord, show 1 < 2 ^ w by omega]) (by wram_words) ?_ ?_
  · refine ⟨heap, heap + R.length, graph, rfl, ?_, graphAt', ?_, recordsZero,
      costs, labelBudget, simulatorBudget, space, smallWords⟩
    · exact ⟨heap, heap + R.length, rfl, recordsAt, le_rfl, inputSpace, bitWord, baseWord, tokenWords⟩
    · change graph + J.solverWords.length ≤ heap + R.length
      omega
  · intro returned finalMemory finalPos post
    change labelNodes J.n (X.outputBase (heap + R.length + I.encode.length) + J.m) ≤ returned ∧
      returned ≤ labelNodes J.n (X.outputBase (heap + R.length + I.encode.length) + J.m) + 6 * J.m ∧
      SignedTableAt finalMemory (labelLabels (X.outputBase (heap + R.length + I.encode.length) + J.m))
        (fun v : Fin N.toInstance.n => N.recoveredPotential f (routingResult solver coins N f).flow (N.vertexEquiv.symm v)) ∧
      ListAt finalMemory (X.outputBase (heap + R.length + I.encode.length)) X.values ∧
      ZeroFrom finalMemory returned ∧
      (∀ address < heap + R.length, finalMemory address = recordMemory address) at post
    obtain ⟨lower, upper, table, vector, fresh, frame⟩ := post
    have outputLength : X.output.length ≤ outputBound N f := output_length_le solver coins N f
    have returnedWord : returned < 2 ^ w := by
      dsimp only [labelNodes, ExecutableEncodedArrayCall.Execution.outputBase] at upper
      omega
    refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
    · refine ⟨lower, upper, table, vector, fresh, ?_⟩
      intro address below
      change address < heap at below
      exact (frame address (by omega)).trans (recordFrame address (Or.inl below))
    · simp only [contract, ExecutableRecoveryRecordBuilder.contract, ExecutableRecordRecovery.contract,
        Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil, J]
      omega

theorem program_meetsContract (w C : ℕ) :
    MeetsContract w (program solver) 0 (contract N f solver coins w C) :=
  meetsContract N f solver coins (hasAt_self (module solver 0)) C

end BuyAtBulkTight.Solver.ExecutableGraphRecovery

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

open WordRAM MinCostFlow.Scaling.Machine
open ExecutableRecoveredArrayLabels ExecutableRecordRecovery

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

/-- The input-record builder, exact solver output, decoder and label
traversal produce the potential of this same two-call result. -/
theorem graph_machine_contract (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls w C : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let N := splitNetwork G M x buying rental s t
    let raw := fun a => (result.first.flow a : ℝ)
    let certified := ExecutableGraphRecovery.contract N raw solver coins w C
    MeetsContract w (ExecutableGraphRecovery.program solver) 0
      { pre := certified.pre
        post := fun args mem returned mem' => certified.post args mem returned mem' ∧
          SignedTableAt mem'
            (labelLabels ((execution solver coins N raw).outputBase
              (args.getD 1 0 + (ExecutableRecoveryRecordBuilder.recordWords N raw).length +
                (inputInstance N raw).encode.length) + (N.recoveryGraph raw).m))
            (fun v : Fin N.toInstance.n => result.potential (N.vertexEquiv.symm v))
        cost := certified.cost } := by
  dsimp only
  let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
  let N := splitNetwork G M x buying rental s t
  let raw := fun a => (result.first.flow a : ℝ)
  have original := ExecutableGraphRecovery.program_meetsContract N raw solver coins w C
  have sameRouting := runWithState_routing_eq G solver coins hM x hx grid buying rental path calls
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ⟨post, ?_⟩, bound⟩
  change SignedTableAt finalState.mem
    (labelLabels ((execution solver coins N raw).outputBase
      (args.getD 1 0 + (ExecutableRecoveryRecordBuilder.recordWords N raw).length +
        (inputInstance N raw).encode.length) + (N.recoveryGraph raw).m))
    (fun v : Fin N.toInstance.n => N.recoveredPotential raw result.second.flow (N.vertexEquiv.symm v))
  change result.second = routingResult solver coins N raw at sameRouting
  rw [sameRouting]
  exact post.2.2.1

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.ExecutableGraphRecovery.meetsContract
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.graph_machine_contract
