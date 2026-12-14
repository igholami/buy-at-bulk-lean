import BuyAtBulkTight.Solver.ExecutableOpeningDiscount
import BuyAtBulkTight.Solver.ExecutableOrderedResourceArcs

set_option autoImplicit false

/-! A fixed linear pass executes the rounded discount between sweeps.
The stored buying and rental cells are copied unchanged. -/

namespace BuyAtBulkTight.Solver.ExecutableDiscountArray

open WordRAM MinCostFlow.Scaling.Machine Sequential.IntegerUpdates
open ExecutableOrderedResourceArcs (VertexRecord)

def next (K : ℕ) (entry : VertexRecord) : VertexRecord :=
  ⟨discountNumerator K entry.opening, entry.buying, entry.rental⟩

def Fits (w K : ℕ) (entry : VertexRecord) : Prop :=
  entry.opening < 2 ^ w ∧ entry.buying < 2 ^ w ∧ entry.rental < 2 ^ w ∧
  ExecutableOpeningDiscount.Fits w K entry.opening

def inputWords (entries : List VertexRecord) : List ℕ := entries.flatMap VertexRecord.words
def outputWords (K : ℕ) (entries : List VertexRecord) : List ℕ :=
  entries.flatMap (fun entry => (next K entry).words)

theorem inputWords_length (entries : List VertexRecord) : (inputWords entries).length = 3 * entries.length :=
  ExecutableOrderedResourceArcs.inputWords_length entries

theorem outputWords_length (K : ℕ) (entries : List VertexRecord) :
    (outputWords K entries).length = 3 * entries.length := by
  induction entries with
  | nil => rfl
  | cons entry entries induction =>
      simp only [outputWords, List.flatMap_cons, List.length_append, VertexRecord.words,
        List.length_cons, List.length_nil] at *
      omega

/-- Arguments `[coefficients,count,K,output]`. -/
def body (self discountCall storeCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 3))
    (.assign 4 (.load (.reg 0)) ;;
     .assign 5 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .assign 6 (.load (.bin .add (.reg 0) (.const 2))) ;;
     .call 7 discountCall [.reg 2, .reg 4] ;;
     .call 8 storeCall [.reg 7, .reg 5, .reg 6, .reg 3] ;;
     .call 9 self [.bin .add (.reg 0) (.const 3), .bin .sub (.reg 1) (.const 1),
       .reg 2, .reg 8] ;;
     .ret (.reg 9))

def module (b : ℕ) : List Stmt :=
  body b (b + 1) (b + 2) :: (ExecutableOpeningDiscount.module ++ ExecutableRecordStore.module)

def program : Program := ⟨module 0⟩

def contract (w K : ℕ) (entries : List VertexRecord) : Contract where
  pre args mem := ∃ coefficient output,
    args = [coefficient, entries.length, K, output] ∧ ListAt mem coefficient (inputWords entries) ∧
    coefficient + 3 * entries.length ≤ output ∧ output + 3 * entries.length < 2 ^ w ∧
    3 < 2 ^ w ∧ ∀ entry ∈ entries, Fits w K entry
  post args mem returned mem' := returned = args.getD 3 0 + 3 * entries.length ∧
    ListAt mem' (args.getD 3 0) (outputWords K entries) ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + 3 * entries.length ≤ address →
      mem' address = mem address
  cost _ _ := 500 * entries.length + 20

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module b))
    (K : ℕ) (entries : List VertexRecord) : MeetsContract w host b (contract w K entries) := by
  induction entries with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨coefficient, output, rfl, _, _, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩ ?_
        simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons entry entries induction =>
      have discountCall := ExecutableOpeningDiscount.meetsContract (w := w)
        (hasAt_append_left (hasAt_tail installed)) K entry.opening
      have storeCall := ExecutableRecordStore.meetsContract (w := w)
        (hasAt_append_right (hasAt_tail installed)) (discountNumerator K entry.opening) entry.buying entry.rental
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨coefficient, output, rfl, inputAt, inputBefore, space, smallWords, fits⟩ := pre
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have KWord : K < 2 ^ w := words K (by simp)
      have countWord : entries.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : entries.length < 2 ^ w := by omega
      simp only [List.length_cons] at inputBefore space
      have inputOneWord : coefficient + 1 < 2 ^ w := by omega
      have inputTwoWord : coefficient + 2 < 2 ^ w := by omega
      have inputNextWord : coefficient + 3 < 2 ^ w := by omega
      have outputNextWord : output + 3 < 2 ^ w := by omega
      obtain ⟨openingWord, buyingWord, rentalWord, discountFits⟩ := fits entry List.mem_cons_self
      have discountedWord := ExecutableOpeningDiscount.value_word discountFits
      have parts : ListAt mem coefficient entry.words ∧
          ListAt mem (coefficient + 3) (inputWords entries) := listAt_append.mp inputAt
      obtain ⟨openingAt, rest⟩ := listAt_cons.mp parts.1
      obtain ⟨buyingAt, rest⟩ := listAt_cons.mp rest
      obtain ⟨rentalAt, _⟩ := listAt_cons.mp rest
      change mem (coefficient + 1) = entry.buying at buyingAt
      have rentalAt' : mem (coefficient + 2) = entry.rental := by simpa only [Nat.add_assoc] using rentalAt
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := entry.opening) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.buying) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.rental) (by eval_expr) ?_
        refine runs_seq_call_le discountCall (vs := [K, entry.opening])
          (by eval_expr) (by wram_words) ⟨rfl, discountFits⟩ ?_
        intro discounted discountMemory discountPos discountPost
        obtain ⟨discounted_eq, memory_eq⟩ := discountPost
        subst discountMemory
        subst discounted
        refine runs_seq_call_le storeCall
          (vs := [discountNumerator K entry.opening, entry.buying, entry.rental, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, outputNextWord⟩ ?_
        intro stored storedMemory storedPos storePost
        change stored = output + 3 ∧ ListAt storedMemory output (next K entry).words ∧
          (∀ address, address < output ∨ output + 3 ≤ address → storedMemory address = mem address) at storePost
        obtain ⟨stored_eq, headAt, headFrame⟩ := storePost
        subst stored
        have beforeFrame : ∀ address < output, storedMemory address = mem address :=
          fun address below => headFrame address (Or.inl below)
        have tailInput : ListAt storedMemory (coefficient + 3) (inputWords entries) :=
          parts.2.of_agree_below (by rw [inputWords_length]; omega) beforeFrame
        refine runs_seq_call_le induction (vs := [coefficient + 3, entries.length, K, output + 3])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
          (by wram_words) ?_ ?_
        · exact ⟨coefficient + 3, output + 3, rfl, tailInput, by omega, by omega, smallWords,
            fun e member => fits e (List.mem_cons_of_mem _ member)⟩
        · intro returned finalMemory finalPos post
          change returned = output + 3 + 3 * entries.length ∧
            ListAt finalMemory (output + 3) (outputWords K entries) ∧
            (∀ address, address < output + 3 ∨ output + 3 + 3 * entries.length ≤ address →
              finalMemory address = storedMemory address) at post
          obtain ⟨returned_eq, tailAt, frame⟩ := post
          have returnedWord : returned < 2 ^ w := by omega
          refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
          · change returned = output + 3 * (entry :: entries).length ∧
              ListAt finalMemory output (outputWords K (entry :: entries)) ∧
              ∀ address, address < output ∨ output + 3 * (entry :: entries).length ≤ address →
                finalMemory address = mem address
            refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
            · change ListAt finalMemory output ((next K entry).words ++ outputWords K entries)
              rw [listAt_append]
              exact ⟨headAt.of_agree_below (by simp [VertexRecord.words])
                (fun address below => frame address (Or.inl below)), tailAt⟩
            · intro address outside
              simp only [List.length_cons] at outside
              exact (frame address (by omega)).trans (headFrame address (by omega))
          · simp only [contract, ExecutableOpeningDiscount.contract, ExecutableRecordStore.contract,
              List.length_cons, Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const,
              argsSize_cons, argsSize_nil]
            omega

theorem program_meetsContract (w K : ℕ) (entries : List VertexRecord) :
    MeetsContract w program 0 (contract w K entries) := meetsContract (hasAt_self (module 0)) K entries

end BuyAtBulkTight.Solver.ExecutableDiscountArray

#print axioms BuyAtBulkTight.Solver.ExecutableDiscountArray.meetsContract
