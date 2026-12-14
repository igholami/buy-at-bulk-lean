import BuyAtBulkTight.Solver.ExecutableOpeningUpdate
import BuyAtBulkTight.Solver.ExecutableOrderedResourceArcs

set_option autoImplicit false

/-!
# A linear stored-price opening update

The fixed scan reads retained triples `[opening,buying,rental]` and the
already returned price array. It writes the next triples, preserving every
cell outside that output interval. Each coordinate calls the exact integer
update procedure once; it makes no MCF or potential-recovery call.
-/

namespace BuyAtBulkTight.Solver.ExecutableOpeningArray

open WordRAM MinCostFlow.Scaling.Machine Sequential.IntegerUpdates
open ExecutableOrderedResourceArcs (VertexRecord)

structure Entry where
  vertex : VertexRecord
  price : ℕ

def Entry.next (entry : Entry) (K : ℕ) : VertexRecord :=
  ⟨updateNumerator K entry.vertex.opening entry.vertex.buying entry.price,
    entry.vertex.buying, entry.vertex.rental⟩

def Entry.Fits (entry : Entry) (w K : ℕ) : Prop :=
  entry.vertex.opening < 2 ^ w ∧ entry.vertex.buying < 2 ^ w ∧
  entry.vertex.rental < 2 ^ w ∧ entry.price < 2 ^ w ∧
  ExecutableOpeningUpdate.Fits w K entry.vertex.opening entry.vertex.buying entry.price

def inputWords (entries : List Entry) : List ℕ := entries.flatMap (fun entry => entry.vertex.words)
def priceWords (entries : List Entry) : List ℕ := entries.map Entry.price
def outputWords (K : ℕ) (entries : List Entry) : List ℕ := entries.flatMap (fun entry => (entry.next K).words)

theorem inputWords_length (entries : List Entry) : (inputWords entries).length = 3 * entries.length := by
  induction entries with
  | nil => rfl
  | cons entry entries induction =>
      simp only [inputWords, List.flatMap_cons, List.length_append, VertexRecord.words,
        List.length_cons, List.length_nil] at *
      omega

theorem outputWords_length (K : ℕ) (entries : List Entry) : (outputWords K entries).length = 3 * entries.length := by
  induction entries with
  | nil => rfl
  | cons entry entries induction =>
      simp only [outputWords, List.flatMap_cons, List.length_append, VertexRecord.words,
        List.length_cons, List.length_nil] at *
      omega

/-- Arguments `[coefficients, prices, count, K, output]`. -/
def body (self updateCall storeCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 2) (.const 0)) (.ret (.reg 4))
    (.assign 5 (.load (.reg 0)) ;;
     .assign 6 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .assign 7 (.load (.bin .add (.reg 0) (.const 2))) ;;
     .assign 8 (.load (.reg 1)) ;;
     .call 9 updateCall [.reg 3, .reg 5, .reg 6, .reg 8] ;;
     .call 10 storeCall [.reg 9, .reg 6, .reg 7, .reg 4] ;;
     .call 11 self [.bin .add (.reg 0) (.const 3), .bin .add (.reg 1) (.const 1),
       .bin .sub (.reg 2) (.const 1), .reg 3, .reg 10] ;;
     .ret (.reg 11))

def module (b : ℕ) : List Stmt :=
  body b (b + 1) (b + 2) :: (ExecutableOpeningUpdate.module ++ ExecutableRecordStore.module)

def program : Program := ⟨module 0⟩

def contract (w K : ℕ) (entries : List Entry) : Contract where
  pre args mem := ∃ coefficient prices output,
    args = [coefficient, prices, entries.length, K, output] ∧
    ListAt mem coefficient (inputWords entries) ∧ ListAt mem prices (priceWords entries) ∧
    coefficient + 3 * entries.length ≤ output ∧ prices + entries.length ≤ output ∧
    output + 3 * entries.length < 2 ^ w ∧ 3 < 2 ^ w ∧ ∀ entry ∈ entries, entry.Fits w K
  post args mem returned mem' := returned = args.getD 4 0 + 3 * entries.length ∧
    ListAt mem' (args.getD 4 0) (outputWords K entries) ∧
    ∀ address, address < args.getD 4 0 ∨ args.getD 4 0 + 3 * entries.length ≤ address →
      mem' address = mem address
  cost _ _ := 700 * entries.length + 20

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module b))
    (K : ℕ) (entries : List Entry) : MeetsContract w host b (contract w K entries) := by
  induction entries with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨coefficient, prices, output, rfl, _, _, _, _, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons entry entries induction =>
      have updateCall := ExecutableOpeningUpdate.meetsContract (w := w)
        (hasAt_append_left (hasAt_tail installed)) K entry.vertex.opening entry.vertex.buying entry.price
      have storeCall := ExecutableRecordStore.meetsContract (w := w)
        (hasAt_append_right (hasAt_tail installed))
        (updateNumerator K entry.vertex.opening entry.vertex.buying entry.price)
        entry.vertex.buying entry.vertex.rental
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨coefficient, prices, output, rfl, inputAt, pricesAt, inputBefore, pricesBefore, space, smallWords, fits⟩ := pre
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have pricesWord : prices < 2 ^ w := words prices (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have KWord : K < 2 ^ w := words K (by simp)
      have countWord : entries.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : entries.length < 2 ^ w := by omega
      simp only [List.length_cons] at inputBefore pricesBefore space
      have inputOneWord : coefficient + 1 < 2 ^ w := by omega
      have inputTwoWord : coefficient + 2 < 2 ^ w := by omega
      have inputNextWord : coefficient + 3 < 2 ^ w := by omega
      have priceNextWord : prices + 1 < 2 ^ w := by omega
      have outputNextWord : output + 3 < 2 ^ w := by omega
      have headFits := fits entry List.mem_cons_self
      obtain ⟨openingWord, buyingWord, rentalWord, priceWord, updateFits⟩ := headFits
      have updatedWord := ExecutableOpeningUpdate.value_word openingWord updateFits
      have parts : ListAt mem coefficient entry.vertex.words ∧
          ListAt mem (coefficient + 3) (inputWords entries) := listAt_append.mp inputAt
      obtain ⟨openingAt, rest⟩ := listAt_cons.mp parts.1
      obtain ⟨buyingAt, rest⟩ := listAt_cons.mp rest
      obtain ⟨rentalAt, _⟩ := listAt_cons.mp rest
      change mem (coefficient + 1) = entry.vertex.buying at buyingAt
      have rentalAt' : mem (coefficient + 2) = entry.vertex.rental := by simpa only [Nat.add_assoc] using rentalAt
      have priceParts : mem prices = entry.price ∧ ListAt mem (prices + 1) (priceWords entries) :=
        listAt_cons.mp pricesAt
      have priceAt := priceParts.1
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := entry.vertex.opening) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.vertex.buying) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.vertex.rental) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.price) (by eval_expr) ?_
        refine runs_seq_call_le updateCall
          (vs := [K, entry.vertex.opening, entry.vertex.buying, entry.price])
          (by eval_expr) (by wram_words) ⟨rfl, updateFits⟩ ?_
        intro updated updateMemory updatePos updatePost
        obtain ⟨updated_eq, memory_eq⟩ := updatePost
        subst updateMemory
        subst updated
        refine runs_seq_call_le storeCall
          (vs := [updateNumerator K entry.vertex.opening entry.vertex.buying entry.price,
            entry.vertex.buying, entry.vertex.rental, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, outputNextWord⟩ ?_
        intro stored storedMemory storedPos storePost
        change stored = output + 3 ∧ ListAt storedMemory output (entry.next K).words ∧
          (∀ address, address < output ∨ output + 3 ≤ address → storedMemory address = mem address) at storePost
        obtain ⟨stored_eq, headAt, headFrame⟩ := storePost
        subst stored
        have beforeFrame : ∀ address < output, storedMemory address = mem address :=
          fun address below => headFrame address (Or.inl below)
        have tailInput : ListAt storedMemory (coefficient + 3) (inputWords entries) :=
          parts.2.of_agree_below (by rw [inputWords_length]; omega) beforeFrame
        have tailPrices : ListAt storedMemory (prices + 1) (priceWords entries) :=
          priceParts.2.of_agree_below (by simp only [priceWords, List.length_map]; omega) beforeFrame
        refine runs_seq_call_le induction
          (vs := [coefficient + 3, prices + 1, entries.length, K, output + 3])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
          (by wram_words) ?_ ?_
        · exact ⟨coefficient + 3, prices + 1, output + 3, rfl, tailInput, tailPrices,
            by omega, by omega, by omega, smallWords,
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
            · change ListAt finalMemory output ((entry.next K).words ++ outputWords K entries)
              rw [listAt_append]
              refine ⟨?_, tailAt⟩
              exact headAt.of_agree_below (by simp [VertexRecord.words])
                (fun address below => frame address (Or.inl below))
            · intro address outside
              simp only [List.length_cons] at outside
              exact (frame address (by omega)).trans (headFrame address (by omega))
          · simp only [contract, ExecutableOpeningUpdate.contract, ExecutableRecordStore.contract,
              List.length_cons, Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const,
              argsSize_cons, argsSize_nil]
            omega

theorem program_meetsContract (w K : ℕ) (entries : List Entry) :
    MeetsContract w program 0 (contract w K entries) :=
  meetsContract (hasAt_self (module 0)) K entries

end BuyAtBulkTight.Solver.ExecutableOpeningArray

#print axioms BuyAtBulkTight.Solver.ExecutableOpeningArray.meetsContract
