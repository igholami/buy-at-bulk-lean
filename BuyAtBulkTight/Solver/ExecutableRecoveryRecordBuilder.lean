import BuyAtBulkTight.Solver.ExecutableRecoveryFields

set_option autoImplicit false

/-!
# Constructing the complete native recovery input records

The source is the actual five-word auxiliary graph layout. The program
loads its two dimensions, writes the raw headers, converts every arc in
native order, writes one minus-one demand per old vertex, and writes the
source demand. The resulting array is exactly the canonical encoder's
record input for the second MCF instance. All these writes are counted.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableRecoveryRecordBuilder

open WordRAM MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableInputLayout ExecutableGraphRecords ExecutableRecoveryFields

/-- Arguments `[graph, output]`. -/
def body (recordCall edgesCall repeatCall : ℕ) : Stmt :=
  .assign 2 (.load (.reg 0)) ;;
  .assign 3 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .call 4 recordCall [.const 0, .const 0, .reg 2, .reg 1] ;;
  .call 5 recordCall [.const 0, .const 0, .reg 3, .reg 4] ;;
  .call 6 edgesCall [.bin .add (.reg 0) (.const 2), .reg 3, .reg 5] ;;
  .call 7 repeatCall [.bin .sub (.reg 2) (.const 1), .const 1, .const 1, .const 1, .reg 6] ;;
  .call 8 recordCall [.const 1, .const 0, .bin .sub (.reg 2) (.const 1), .reg 7] ;;
  .ret (.reg 8)

def repeatBase (b : ℕ) : ℕ := b + 2 + (ExecutableGraphRecords.module (b + 2)).length

def module (b : ℕ) : List Stmt :=
  body (b + 1) (b + 2) (repeatBase b) ::
    (ExecutableRecordStore.module ++ (ExecutableGraphRecords.module (b + 2) ++
      ExecutableRepeatedRecords.module (repeatBase b)))

private theorem append_blocks {original before after : ℕ → ℕ} {output p q : ℕ}
    {previous block : List ℕ} (previousLength : previous.length = p) (blockLength : block.length = q)
    (previousAt : ListAt before output previous)
    (previousFrame : ∀ address, address < output ∨ output + p ≤ address → before address = original address)
    (blockAt : ListAt after (output + p) block)
    (blockFrame : ∀ address, address < output + p ∨ output + p + q ≤ address → after address = before address) :
    ListAt after output (previous ++ block) ∧
      ∀ address, address < output ∨ output + (p + q) ≤ address → after address = original address := by
  constructor
  · rw [listAt_append, previousLength]
    exact ⟨previousAt.of_agree_below (by rw [previousLength])
      (fun address below => blockFrame address (Or.inl below)), blockAt⟩
  · intro address outside
    exact (blockFrame address (by omega)).trans (previousFrame address (by omega))

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (f : A → ℝ)

def recordWords : List ℕ := records (instanceTokens (ExecutableRecordRecovery.inputInstance N f))

def contract (w : ℕ) : Contract where
  pre args mem := ∃ graph output, args = [graph, output] ∧
    ListAt mem graph (N.recoveryGraph f).solverWords ∧
    graph + (N.recoveryGraph f).solverWords.length ≤ output ∧
    output + (recordWords N f).length < 2 ^ w ∧
    (∀ value ∈ (N.recoveryGraph f).solverWords, value < 2 ^ w) ∧ 5 < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 1 0 + (recordWords N f).length ∧ ListAt mem' (args.getD 1 0) (recordWords N f) ∧
    ∀ address, address < args.getD 1 0 ∨ args.getD 1 0 + (recordWords N f).length ≤ address →
      mem' address = mem address
  cost _ _ := 450 * (N.recoveryGraph f).m + 80 * N.toInstance.n + 400

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) : MeetsContract w host b (contract N f w) := by
  have installedRest := hasAt_append_right (hasAt_tail installed)
  have recordInstalled : host.HasAt (b + 1) ExecutableRecordStore.module :=
    hasAt_append_left (hasAt_tail installed)
  have edgesInstalled : host.HasAt (b + 2) (ExecutableGraphRecords.module (b + 2)) :=
    hasAt_append_left installedRest
  have repeatInstalled : host.HasAt (repeatBase b) (ExecutableRepeatedRecords.module (repeatBase b)) :=
    hasAt_append_right installedRest
  let J := N.recoveryGraph f
  let arcs := graphArcs J
  let arcWords := outputWords arcs
  let demandWords := ExecutableRepeatedRecords.outputWords N.toInstance.n 1 1 1
  have arcCount : arcs.length = J.m := List.length_ofFn
  have arcLength : arcWords.length = 15 * J.m := by rw [outputWords_length, arcCount]
  have demandLength : demandWords.length = 3 * N.toInstance.n :=
    ExecutableRepeatedRecords.outputWords_length _ _ _ _
  have recordLength : (recordWords N f).length = 9 + 15 * J.m + 3 * N.toInstance.n := native_record_length N f
  have oldCount : J.n - 1 = N.toInstance.n := Nat.add_sub_cancel _ _
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨graph, output, rfl, graphAt, graphBefore, space, fieldsWord, smallWords⟩ := pre
  change ListAt mem graph J.solverWords at graphAt
  change graph + J.solverWords.length ≤ output at graphBefore
  change ∀ value ∈ J.solverWords, value < 2 ^ w at fieldsWord
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have zeroWord : 0 < 2 ^ w := by omega
  have oneWord : 1 < 2 ^ w := by omega
  have twoWord : 2 < 2 ^ w := by omega
  have vertexWord : J.n < 2 ^ w := fieldsWord J.n (by rw [solverWords_eq]; simp)
  have arcWord : J.m < 2 ^ w := fieldsWord J.m (by rw [solverWords_eq]; simp)
  have oldWord : N.toInstance.n < 2 ^ w := by change N.toInstance.n + 1 < 2 ^ w at vertexWord; omega
  have oldCardWord : Fintype.card V < 2 ^ w := oldWord
  have graphLength : J.solverWords.length = 2 + (inputWords arcs).length := by
    rw [solverWords_eq]
    simp only [List.length_cons, arcs]
    omega
  have graphHeadWord : graph + 1 < 2 ^ w := by omega
  have graphEdgesWord : graph + 2 < 2 ^ w := by omega
  change ListAt mem graph J.solverWords at graphAt
  rw [solverWords_eq] at graphAt
  obtain ⟨verticesAt, rest⟩ := listAt_cons.mp graphAt
  obtain ⟨arcsAt, arcInputAt⟩ := listAt_cons.mp rest
  have arcInputAt' : ListAt mem (graph + 2) (inputWords arcs) := by
    simpa only [Nat.add_assoc] using arcInputAt
  have arcInputWords : ∀ value ∈ inputWords arcs, value < 2 ^ w := by
    intro value member
    apply fieldsWord value
    rw [solverWords_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
  have edgesCall := ExecutableGraphRecords.meetsContract smallWords edgesInstalled arcs
  have repeatCall := ExecutableRepeatedRecords.meetsContract oneWord repeatInstalled N.toInstance.n 1 1 1
  have endHeader1 : output + 3 < 2 ^ w := by omega
  have endHeader2 : output + 6 < 2 ^ w := by omega
  have endEdges : output + 6 + 15 * J.m < 2 ^ w := by omega
  have endDemands : output + 6 + 15 * J.m + 3 * N.toInstance.n < 2 ^ w := by omega
  have endFinal : output + 6 + 15 * J.m + 3 * N.toInstance.n + 3 < 2 ^ w := by omega
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := J.n) (by eval_expr) ?_
  refine runs_seq_assign_le (v := J.m) (by eval_expr) ?_
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) recordInstalled 0 0 J.n)
    (vs := [0, 0, J.n, output]) (by eval_expr) (by wram_words) ⟨output, rfl, endHeader1⟩ ?_
  intro next firstMemory firstPos firstPost
  change next = output + 3 ∧ ListAt firstMemory output [0, 0, J.n] ∧
    (∀ address, address < output ∨ output + 3 ≤ address → firstMemory address = mem address) at firstPost
  obtain ⟨next_eq, firstAt, firstFrame⟩ := firstPost
  subst next
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) recordInstalled 0 0 J.m)
    (vs := [0, 0, J.m, output + 3]) (by eval_expr) (by wram_words)
    ⟨output + 3, rfl, by omega⟩ ?_
  intro next secondMemory secondPos secondPost
  change next = output + 3 + 3 ∧ ListAt secondMemory (output + 3) [0, 0, J.m] ∧
    (∀ address, address < output + 3 ∨ output + 3 + 3 ≤ address →
      secondMemory address = firstMemory address) at secondPost
  obtain ⟨next_eq, secondAt, secondFrame⟩ := secondPost
  have next_eq' : next = output + 6 := by omega
  clear next_eq
  subst next
  have headers := append_blocks (p := 3) (q := 3) rfl rfl firstAt firstFrame secondAt secondFrame
  have inputAt : ListAt secondMemory (graph + 2) (inputWords arcs) :=
    arcInputAt'.of_agree_below (by omega) (fun address before => headers.2 address (Or.inl before))
  refine runs_seq_call_le edgesCall (vs := [graph + 2, arcs.length, output + 6])
    (by rw [arcCount]; eval_expr) (by rw [arcCount]; wram_words)
    ⟨graph + 2, output + 6, rfl, inputAt, by omega, by change output + 6 + arcWords.length < 2 ^ w; omega,
      arcInputWords⟩ ?_
  intro next edgeMemory edgePos edgePost
  change next = output + 6 + arcWords.length ∧ ListAt edgeMemory (output + 6) arcWords ∧
    (∀ address, address < output + 6 ∨ output + 6 + arcWords.length ≤ address →
      edgeMemory address = secondMemory address) at edgePost
  rw [arcLength] at edgePost
  obtain ⟨next_eq, edgesAt, edgesFrame⟩ := edgePost
  subst next
  have withEdges := append_blocks (p := 6) (q := 15 * J.m) (by rfl) arcLength headers.1 headers.2 edgesAt edgesFrame
  refine runs_seq_call_le repeatCall
    (vs := [N.toInstance.n, 1, 1, 1, output + 6 + 15 * J.m])
    (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, oldCount, oneWord, oldWord, oldCardWord])
    (by wram_words) ⟨output + 6 + 15 * J.m, rfl, endDemands⟩ ?_
  intro next demandMemory demandPos demandPost
  change next = output + 6 + 15 * J.m + 3 * N.toInstance.n ∧
    ListAt demandMemory (output + 6 + 15 * J.m) demandWords ∧
    (∀ address, address < output + 6 + 15 * J.m ∨
      output + 6 + 15 * J.m + 3 * N.toInstance.n ≤ address →
      demandMemory address = edgeMemory address) at demandPost
  obtain ⟨next_eq, demandsAt, demandsFrame⟩ := demandPost
  subst next
  have withDemands := append_blocks (p := 6 + 15 * J.m) (q := 3 * N.toInstance.n)
    (by simp only [List.length_append, List.length_cons, List.length_nil, arcLength]) demandLength
    withEdges.1 withEdges.2 (by simpa only [Nat.add_assoc] using demandsAt)
    (by simpa only [Nat.add_assoc] using demandsFrame)
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) recordInstalled 1 0 N.toInstance.n)
    (vs := [1, 0, N.toInstance.n, output + 6 + 15 * J.m + 3 * N.toInstance.n])
    (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, oldCount, oneWord, oldWord, oldCardWord])
    (by wram_words) ⟨_, rfl, endFinal⟩ ?_
  intro returned finalMemory finalPos finalPost
  change returned = output + 6 + 15 * J.m + 3 * N.toInstance.n + 3 ∧
    ListAt finalMemory (output + 6 + 15 * J.m + 3 * N.toInstance.n) [1, 0, N.toInstance.n] ∧
    (∀ address, address < output + 6 + 15 * J.m + 3 * N.toInstance.n ∨
      output + 6 + 15 * J.m + 3 * N.toInstance.n + 3 ≤ address →
      finalMemory address = demandMemory address) at finalPost
  obtain ⟨returned_eq, sourceAt, sourceFrame⟩ := finalPost
  have complete := append_blocks (p := 6 + 15 * J.m + 3 * N.toInstance.n) (q := 3)
    (by simp only [List.length_append, List.length_cons, List.length_nil, arcLength, demandLength]) rfl
    withDemands.1 withDemands.2 (by simpa only [Nat.add_assoc] using sourceAt)
    (by simpa only [Nat.add_assoc] using sourceFrame)
  have returnedWord : returned < 2 ^ w := by omega
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · change returned = output + (recordWords N f).length ∧ ListAt finalMemory output (recordWords N f) ∧
      ∀ address, address < output ∨ output + (recordWords N f).length ≤ address → finalMemory address = mem address
    refine ⟨by omega, ?_, ?_⟩
    · change ListAt finalMemory output (records (instanceTokens (ExecutableRecordRecovery.inputInstance N f)))
      rw [native_record_words]
      simpa only [List.append_assoc] using complete.1
    · intro address outside
      exact complete.2 address (by omega)
  · simp only [contract, ExecutableRecordStore.contract, ExecutableGraphRecords.contract,
      ExecutableRepeatedRecords.contract, Expr.size_reg, Expr.size_bin, Expr.size_load,
      Expr.size_const, argsSize_cons, argsSize_nil, arcCount, J]
    omega

end BuyAtBulkTight.Solver.ExecutableRecoveryRecordBuilder

#print axioms BuyAtBulkTight.Solver.ExecutableRecoveryRecordBuilder.meetsContract
