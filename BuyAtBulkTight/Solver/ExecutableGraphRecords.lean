import BuyAtBulkTight.Solver.ExecutableEdgeRecords

set_option autoImplicit false

/-!
# Building ordered edge field arrays from five-word graph records

Each arc is read once, and its five tagged canonical-input fields are written
in the same order. The machine does not enumerate paths or choose a finite
permutation. Its count is linear in the number of stored arc records.
-/

namespace BuyAtBulkTight.Solver.ExecutableGraphRecords

open WordRAM MinCostFlow.Scaling.Machine ExecutableInputLayout

structure ArcRecord where
  tail : ℕ
  head : ℕ
  capacity : ℕ
  cost : ℤ

def ArcRecord.words (arc : ArcRecord) : List ℕ :=
  ExecutableEdgeRecords.edgeWords arc.tail arc.head arc.capacity arc.cost

def ArcRecord.fields (arc : ArcRecord) : List Token :=
  ExecutableEdgeRecords.edgeFields arc.tail arc.head arc.capacity arc.cost

def inputWords (arcs : List ArcRecord) : List ℕ := arcs.flatMap ArcRecord.words

def fieldTokens (arcs : List ArcRecord) : List Token := arcs.flatMap ArcRecord.fields

def outputWords (arcs : List ArcRecord) : List ℕ := records (fieldTokens arcs)

theorem inputWords_length (arcs : List ArcRecord) : (inputWords arcs).length = 5 * arcs.length := by
  induction arcs with
  | nil => rfl
  | cons arc arcs induction =>
      simp only [inputWords, List.flatMap_cons, List.length_append, List.length_cons,
        Nat.mul_succ] at *
      change 5 + _ = _
      omega

theorem outputWords_cons (arc : ArcRecord) (arcs : List ArcRecord) :
    outputWords (arc :: arcs) = records arc.fields ++ outputWords arcs := by
  simp only [outputWords, fieldTokens, List.flatMap_cons, records, List.flatMap_append]

theorem arc_output_length (arc : ArcRecord) : (records arc.fields).length = 15 := by
  rw [records_length]
  rfl

theorem outputWords_length (arcs : List ArcRecord) : (outputWords arcs).length = 15 * arcs.length := by
  induction arcs with
  | nil => rfl
  | cons arc arcs induction =>
      rw [outputWords_cons, List.length_append, arc_output_length, induction, List.length_cons]
      omega

/-- Arguments `[edgeRecords, arcCount, output]`. -/
def body (self edgeCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 2))
    (.call 3 edgeCall [.reg 0, .reg 2] ;;
     .call 4 self [.bin .add (.reg 0) (.const 5), .bin .sub (.reg 1) (.const 1), .reg 3] ;;
     .ret (.reg 4))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableEdgeRecords.module (b + 1)

def contract (w : ℕ) (arcs : List ArcRecord) : Contract where
  pre args mem := ∃ input output, args = [input, arcs.length, output] ∧
    ListAt mem input (inputWords arcs) ∧ input + (inputWords arcs).length ≤ output ∧
    output + (outputWords arcs).length < 2 ^ w ∧ ∀ value ∈ inputWords arcs, value < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 2 0 + (outputWords arcs).length ∧
    ListAt mem' (args.getD 2 0) (outputWords arcs) ∧
    ∀ address, address < args.getD 2 0 ∨ args.getD 2 0 + (outputWords arcs).length ≤ address →
      mem' address = mem address
  cost _ _ := 450 * arcs.length + 10

theorem meetsContract {w b : ℕ} {host : Program}
    (smallWords : 5 < 2 ^ w) (installed : host.HasAt b (module b)) (arcs : List ArcRecord) :
    MeetsContract w host b (contract w arcs) := by
  induction arcs with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, _, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons arc arcs induction =>
      have edgeCall := ExecutableEdgeRecords.meetsContract (w := w) (hasAt_tail installed)
        arc.tail arc.head arc.capacity arc.cost
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, inputAt, before, space, fieldsWord⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have countWord : arcs.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : arcs.length < 2 ^ w := by omega
      have inputLength : (inputWords (arc :: arcs)).length = 5 + (inputWords arcs).length := by
        simp only [inputWords, List.flatMap_cons, List.length_append]
        rfl
      have outputLength : (outputWords (arc :: arcs)).length = 15 + (outputWords arcs).length := by
        rw [outputWords_cons, List.length_append, arc_output_length]
      have nextInputWord : input + 5 < 2 ^ w := by omega
      have nextOutputWord : output + 15 < 2 ^ w := by omega
      have parts : ListAt mem input arc.words ∧
          ListAt mem (input + 5) (inputWords arcs) := listAt_append.mp inputAt
      have arcWords : ∀ value ∈ arc.words, value < 2 ^ w := by
        intro value member
        exact fieldsWord value (List.mem_append_left _ member)
      have tailWords : ∀ value ∈ inputWords arcs, value < 2 ^ w := by
        intro value member
        exact fieldsWord value (List.mem_append_right _ member)
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_call_le edgeCall (vs := [input, output]) (by eval_expr) (by wram_words)
          ⟨input, output, rfl, parts.1, by omega, nextOutputWord, arcWords⟩ ?_
        intro nextOutput arcMemory arcPos arcPost
        change nextOutput = output + 15 ∧ ListAt arcMemory output (records arc.fields) ∧
          (∀ address, address < output ∨ output + 15 ≤ address → arcMemory address = mem address) at arcPost
        obtain ⟨nextOutput_eq, arcAt, arcFrame⟩ := arcPost
        subst nextOutput
        have tailAt : ListAt arcMemory (input + 5) (inputWords arcs) :=
          parts.2.of_agree_below (by omega) (fun address below => arcFrame address (Or.inl below))
        refine runs_seq_call_le induction (vs := [input + 5, arcs.length, output + 15])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState,
            show 1 < 2 ^ w by omega, tailCountWord]) (by wram_words)
          ⟨input + 5, output + 15, rfl, tailAt, by omega, by omega, tailWords⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + 15 + (outputWords arcs).length ∧
          ListAt finalMemory (output + 15) (outputWords arcs) ∧
          (∀ address, address < output + 15 ∨ output + 15 + (outputWords arcs).length ≤ address →
            finalMemory address = arcMemory address) at post
        obtain ⟨returned_eq, outputAt, frame⟩ := post
        have returnedWord : returned < 2 ^ w := by omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · change returned = output + (outputWords (arc :: arcs)).length ∧
            ListAt finalMemory output (outputWords (arc :: arcs)) ∧
            ∀ address, address < output ∨ output + (outputWords (arc :: arcs)).length ≤ address →
              finalMemory address = mem address
          refine ⟨by omega, ?_, ?_⟩
          · rw [outputWords_cons, listAt_append]
            exact ⟨arcAt.of_agree_below (by rw [arc_output_length])
              (fun address below => frame address (Or.inl below)), by simpa only [arc_output_length] using outputAt⟩
          · intro address outside
            exact (frame address (by omega)).trans (arcFrame address (by omega))
        · simp only [contract, ExecutableEdgeRecords.contract, List.length_cons,
            Expr.size_bin, Expr.size_reg, Expr.size_const, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableGraphRecords

#print axioms BuyAtBulkTight.Solver.ExecutableGraphRecords.meetsContract
