import BuyAtBulkTight.Solver.ExecutableOrderedResourceArcs

set_option autoImplicit false

/-!
# Refreshing a request's rental row in the maintained triples

The scan preserves the current opening numerator and global buying integer,
reads the next request's rental row, and writes the resulting triples.
It performs one fixed record store per vertex and preserves every other
memory cell. This is the physical input handoff between different requests
of the outer sequential loop.
-/

namespace BuyAtBulkTight.Solver.ExecutableRentalRefresh

open WordRAM MinCostFlow.Scaling.Machine
open ExecutableOrderedResourceArcs (VertexRecord)

structure Entry where
  vertex : VertexRecord
  rental : ℕ

def Entry.next (entry : Entry) : VertexRecord := ⟨entry.vertex.opening, entry.vertex.buying, entry.rental⟩

def Entry.Fits (entry : Entry) (w : ℕ) : Prop :=
  entry.vertex.opening < 2 ^ w ∧ entry.vertex.buying < 2 ^ w ∧ entry.rental < 2 ^ w

def inputWords (entries : List Entry) : List ℕ := entries.flatMap (fun entry => entry.vertex.words)
def rentalWords (entries : List Entry) : List ℕ := entries.map Entry.rental
def outputWords (entries : List Entry) : List ℕ := entries.flatMap (fun entry => entry.next.words)

theorem inputWords_length (entries : List Entry) : (inputWords entries).length = 3 * entries.length := by
  induction entries with
  | nil => rfl
  | cons entry entries induction =>
      simp only [inputWords, List.flatMap_cons, List.length_append, VertexRecord.words,
        List.length_cons, List.length_nil] at *
      omega

theorem outputWords_length (entries : List Entry) : (outputWords entries).length = 3 * entries.length := by
  induction entries with
  | nil => rfl
  | cons entry entries induction =>
      simp only [outputWords, List.flatMap_cons, List.length_append, VertexRecord.words,
        List.length_cons, List.length_nil] at *
      omega

/-- Arguments `[coefficients,rentals,count,output]`. -/
def body (self storeCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 2) (.const 0)) (.ret (.reg 3))
    (.assign 4 (.load (.reg 0)) ;;
     .assign 5 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .assign 6 (.load (.reg 1)) ;;
     .call 7 storeCall [.reg 4, .reg 5, .reg 6, .reg 3] ;;
     .call 8 self [.bin .add (.reg 0) (.const 3), .bin .add (.reg 1) (.const 1),
       .bin .sub (.reg 2) (.const 1), .reg 7] ;;
     .ret (.reg 8))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableRecordStore.module

def program : Program := ⟨module 0⟩

def contract (w : ℕ) (entries : List Entry) : Contract where
  pre args mem := ∃ coefficient rentals output,
    args = [coefficient, rentals, entries.length, output] ∧
    ListAt mem coefficient (inputWords entries) ∧ ListAt mem rentals (rentalWords entries) ∧
    coefficient + 3 * entries.length ≤ output ∧ rentals + entries.length ≤ output ∧
    output + 3 * entries.length < 2 ^ w ∧ 3 < 2 ^ w ∧ ∀ entry ∈ entries, entry.Fits w
  post args mem returned mem' := returned = args.getD 3 0 + 3 * entries.length ∧
    ListAt mem' (args.getD 3 0) (outputWords entries) ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + 3 * entries.length ≤ address →
      mem' address = mem address
  cost _ _ := 250 * entries.length + 20

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module b))
    (entries : List Entry) : MeetsContract w host b (contract w entries) := by
  induction entries with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨coefficient, rentals, output, rfl, _, _, _, _, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩ ?_
        simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons entry entries induction =>
      have storeCall := ExecutableRecordStore.meetsContract (w := w) (hasAt_tail installed)
        entry.vertex.opening entry.vertex.buying entry.rental
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨coefficient, rentals, output, rfl, inputAt, rentalsAt, inputBefore, rentalsBefore, space, smallWords, fits⟩ := pre
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have rentalsWord : rentals < 2 ^ w := words rentals (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have countWord : entries.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : entries.length < 2 ^ w := by omega
      simp only [List.length_cons] at inputBefore rentalsBefore space
      have inputOneWord : coefficient + 1 < 2 ^ w := by omega
      have inputNextWord : coefficient + 3 < 2 ^ w := by omega
      have rentalNextWord : rentals + 1 < 2 ^ w := by omega
      have outputNextWord : output + 3 < 2 ^ w := by omega
      obtain ⟨openingWord, buyingWord, rentalWord⟩ := fits entry List.mem_cons_self
      have parts : ListAt mem coefficient entry.vertex.words ∧
          ListAt mem (coefficient + 3) (inputWords entries) := listAt_append.mp inputAt
      obtain ⟨openingAt, rest⟩ := listAt_cons.mp parts.1
      obtain ⟨buyingAt, _⟩ := listAt_cons.mp rest
      change mem (coefficient + 1) = entry.vertex.buying at buyingAt
      have rentalParts : mem rentals = entry.rental ∧ ListAt mem (rentals + 1) (rentalWords entries) :=
        listAt_cons.mp rentalsAt
      have rentalAt := rentalParts.1
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := entry.vertex.opening) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.vertex.buying) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.rental) (by eval_expr) ?_
        refine runs_seq_call_le storeCall
          (vs := [entry.vertex.opening, entry.vertex.buying, entry.rental, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, outputNextWord⟩ ?_
        intro stored storedMemory storedPos storePost
        change stored = output + 3 ∧ ListAt storedMemory output entry.next.words ∧
          (∀ address, address < output ∨ output + 3 ≤ address → storedMemory address = mem address) at storePost
        obtain ⟨stored_eq, headAt, headFrame⟩ := storePost
        subst stored
        have beforeFrame : ∀ address < output, storedMemory address = mem address :=
          fun address below => headFrame address (Or.inl below)
        have tailInput : ListAt storedMemory (coefficient + 3) (inputWords entries) :=
          parts.2.of_agree_below (by rw [inputWords_length]; omega) beforeFrame
        have tailRentals : ListAt storedMemory (rentals + 1) (rentalWords entries) :=
          rentalParts.2.of_agree_below (by simp only [rentalWords, List.length_map]; omega) beforeFrame
        refine runs_seq_call_le induction (vs := [coefficient + 3, rentals + 1, entries.length, output + 3])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
          (by wram_words) ?_ ?_
        · exact ⟨coefficient + 3, rentals + 1, output + 3, rfl, tailInput, tailRentals,
            by omega, by omega, by omega, smallWords,
            fun e member => fits e (List.mem_cons_of_mem _ member)⟩
        · intro returned finalMemory finalPos post
          change returned = output + 3 + 3 * entries.length ∧
            ListAt finalMemory (output + 3) (outputWords entries) ∧
            (∀ address, address < output + 3 ∨ output + 3 + 3 * entries.length ≤ address →
              finalMemory address = storedMemory address) at post
          obtain ⟨returned_eq, tailAt, frame⟩ := post
          have returnedWord : returned < 2 ^ w := by omega
          refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
          · change returned = output + 3 * (entry :: entries).length ∧
              ListAt finalMemory output (outputWords (entry :: entries)) ∧
              ∀ address, address < output ∨ output + 3 * (entry :: entries).length ≤ address →
                finalMemory address = mem address
            refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
            · change ListAt finalMemory output (entry.next.words ++ outputWords entries)
              rw [listAt_append]
              refine ⟨headAt.of_agree_below (by simp [VertexRecord.words])
                (fun address below => frame address (Or.inl below)), tailAt⟩
            · intro address outside
              simp only [List.length_cons] at outside
              exact (frame address (by omega)).trans (headFrame address (by omega))
          · simp only [contract, ExecutableRecordStore.contract, List.length_cons, Expr.size_reg,
              Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
            omega

theorem program_meetsContract (w : ℕ) (entries : List Entry) :
    MeetsContract w program 0 (contract w entries) := meetsContract (hasAt_self (module 0)) entries

end BuyAtBulkTight.Solver.ExecutableRentalRefresh

#print axioms BuyAtBulkTight.Solver.ExecutableRentalRefresh.meetsContract
