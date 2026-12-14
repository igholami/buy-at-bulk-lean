import BuyAtBulkTight.Solver.ExecutableStoredPrice

set_option autoImplicit false

/-!
# A linear scan of prices after one recovery

The query records contain two native vertex indices and the addresses of
the retained rental/opening cells. Every query reads the same observable
recovery trailer, so no MCF call or label traversal is repeated per vertex.
The output consists of the exact unsigned saturation-masked prices.
-/

namespace BuyAtBulkTight.Solver.ExecutablePriceArray

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine

structure Query (n : ℕ) where
  inputVertex : Fin n
  outputVertex : Fin n
  rentalCell : ℕ
  openingCell : ℕ
  rental : ℕ
  opening : ℕ

def Query.words {n : ℕ} (q : Query n) : List ℕ :=
  [q.inputVertex.val, q.outputVertex.val, q.rentalCell, q.openingCell]

def Query.StoredBelow {n : ℕ} (q : Query n) (mem : ℕ → ℕ) (heap : ℕ) : Prop :=
  mem q.rentalCell = q.rental ∧ mem q.openingCell = q.opening ∧ q.rentalCell < heap ∧ q.openingCell < heap

def Query.Fits {n : ℕ} (q : Query n) (w : ℕ) (labels : Fin n → ℤ) : Prop :=
  (labels q.inputVertex).natAbs + (labels q.outputVertex).natAbs + q.rental < 2 ^ w ∧ q.opening < 2 ^ w

def Query.price {n : ℕ} (q : Query n) (M : ℕ) (labels : Fin n → ℤ) : ℕ :=
  ExecutableMaskedPrice.value M q.opening q.rental (labels q.inputVertex) (labels q.outputVertex)

def inputWords {n : ℕ} (queries : List (Query n)) : List ℕ := queries.flatMap Query.words

def outputWords {n : ℕ} (M : ℕ) (labels : Fin n → ℤ) (queries : List (Query n)) : List ℕ :=
  queries.map (fun q => q.price M labels)

theorem inputWords_length {n : ℕ} (queries : List (Query n)) :
    (inputWords queries).length = 4 * queries.length := by
  induction queries with
  | nil => rfl
  | cons q qs induction =>
      simp only [inputWords, List.flatMap_cons, List.length_append, List.length_cons] at *
      change 4 + _ = _
      omega

theorem outputWords_length {n : ℕ} (M : ℕ) (labels : Fin n → ℤ) (queries : List (Query n)) :
    (outputWords M labels queries).length = queries.length := List.length_map _

/-- Arguments `[queries, queryCount, recoveryEnd, M, output]`. -/
def body (self priceCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 4))
    (.assign 5 (.load (.reg 0)) ;;
     .assign 6 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .assign 7 (.load (.bin .add (.reg 0) (.const 2))) ;;
     .assign 8 (.load (.bin .add (.reg 0) (.const 3))) ;;
     .call 9 priceCall [.reg 2, .reg 5, .reg 6, .reg 7, .reg 8, .reg 3] ;;
     .store (.reg 4) (.reg 9) ;;
     .call 10 self [.bin .add (.reg 0) (.const 4), .bin .sub (.reg 1) (.const 1),
       .reg 2, .reg 3, .bin .add (.reg 4) (.const 1)] ;;
     .ret (.reg 10))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableStoredPrice.module (b + 1)

def program : Program := ⟨module 0⟩

def contract {n : ℕ} (w M : ℕ) (labels : Fin n → ℤ) (queries : List (Query n)) : Contract where
  pre args mem := ∃ input recoveryEnd output, args = [input, queries.length, recoveryEnd, M, output] ∧
    ListAt mem input (inputWords queries) ∧ input + (inputWords queries).length ≤ output ∧
    0 < recoveryEnd ∧ recoveryEnd ≤ output ∧
    SignedTableAt mem (mem (recoveryEnd - 1)) labels ∧ mem (recoveryEnd - 1) + 2 * n ≤ output ∧
    (∀ q ∈ queries, q.StoredBelow mem output) ∧ (∀ q ∈ queries, q.Fits w labels) ∧
    output + queries.length < 2 ^ w ∧ 4 < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 4 0 + queries.length ∧
    ListAt mem' (args.getD 4 0) (outputWords M labels queries) ∧
    ∀ address, address < args.getD 4 0 ∨ args.getD 4 0 + queries.length ≤ address → mem' address = mem address
  cost _ _ := 450 * queries.length + 20

theorem meetsContract {w b n : ℕ} {host : Program} (installed : host.HasAt b (module b))
    (M : ℕ) (labels : Fin n → ℤ) (queries : List (Query n)) :
    MeetsContract w host b (contract w M labels queries) := by
  induction queries with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, recoveryEnd, output, rfl, _, _, _, _, _, _, _, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons q qs induction =>
      have priceCall := ExecutableStoredPrice.meetsContract (w := w) (hasAt_tail installed)
        M q.opening q.rental labels q.inputVertex q.outputVertex
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, recoveryEnd, output, rfl, inputAt, before, positive, recoveryBefore,
        table, tableBefore, stored, fits, space, smallWords⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have recoveryWord : recoveryEnd < 2 ^ w := words recoveryEnd (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have MWord : M < 2 ^ w := words M (by simp)
      have countWord : qs.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : qs.length < 2 ^ w := by omega
      have inputLength : (inputWords (q :: qs)).length = 4 + (inputWords qs).length := by
        simp only [inputWords, List.flatMap_cons, List.length_append]
        rfl
      have address1 : input + 1 < 2 ^ w := by omega
      have address2 : input + 2 < 2 ^ w := by omega
      have address3 : input + 3 < 2 ^ w := by omega
      have nextInputWord : input + 4 < 2 ^ w := by omega
      have nextOutputWord : output + 1 < 2 ^ w := by simp only [List.length_cons] at space; omega
      have parts : ListAt mem input q.words ∧ ListAt mem (input + 4) (inputWords qs) := listAt_append.mp inputAt
      have headStored := stored q List.mem_cons_self
      have headFits := fits q List.mem_cons_self
      have inBound := q.inputVertex.isLt
      have outBound := q.outputVertex.isLt
      have inputIndexWord : q.inputVertex.val < 2 ^ w := by omega
      have outputIndexWord : q.outputVertex.val < 2 ^ w := by omega
      have rentalCellWord : q.rentalCell < 2 ^ w := headStored.2.2.1.trans outputWord
      have openingCellWord : q.openingCell < 2 ^ w := headStored.2.2.2.trans outputWord
      obtain ⟨inputIndexAt, rest⟩ := listAt_cons.mp parts.1
      obtain ⟨outputIndexAt, rest⟩ := listAt_cons.mp rest
      obtain ⟨rentalCellAt, rest⟩ := listAt_cons.mp rest
      obtain ⟨openingCellAt, _⟩ := listAt_cons.mp rest
      change mem (input + 1) = q.outputVertex.val at outputIndexAt
      have rentalCellAt' : mem (input + 2) = q.rentalCell := by simpa only [Nat.add_assoc] using rentalCellAt
      have openingCellAt' : mem (input + 3) = q.openingCell := by simpa only [Nat.add_assoc] using openingCellAt
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := q.inputVertex.val) (by eval_expr) ?_
        refine runs_seq_assign_le (v := q.outputVertex.val) (by eval_expr) ?_
        refine runs_seq_assign_le (v := q.rentalCell) (by eval_expr) ?_
        refine runs_seq_assign_le (v := q.openingCell) (by eval_expr) ?_
        refine runs_seq_call_le priceCall
          (vs := [recoveryEnd, q.inputVertex.val, q.outputVertex.val, q.rentalCell, q.openingCell, M])
          (by eval_expr) (by wram_words)
          ⟨recoveryEnd, q.rentalCell, q.openingCell, rfl, positive, table, headStored.1,
            headStored.2.1, by change mem (recoveryEnd - 1) + 2 * n < 2 ^ w; omega,
            headFits.1, headFits.2, by omega⟩ ?_
        intro price priceMemory pricePos pricePost
        obtain ⟨price_eq, memory_eq⟩ := pricePost
        subst priceMemory
        have priceWord : price < 2 ^ w := by
          rw [price_eq]
          exact (ExecutableStoredPrice.value_le_magnitudes M q.opening q.rental
            (labels q.inputVertex) (labels q.outputVertex)).trans_lt headFits.1
        refine runs_seq_store_le (x := output) (v := price) (by eval_expr) (by eval_expr) ?_
        let nextMemory := Function.update mem output price
        have storeFrame : ∀ address < output, nextMemory address = mem address := by
          intro address below
          exact Function.update_of_ne (by omega) _ _
        have trailer : nextMemory (recoveryEnd - 1) = mem (recoveryEnd - 1) := storeFrame _ (by omega)
        have nextTable : SignedTableAt nextMemory (nextMemory (recoveryEnd - 1)) labels := by
          rw [trailer]
          exact table.of_agree_below tableBefore storeFrame
        have tailAt : ListAt nextMemory (input + 4) (inputWords qs) :=
          parts.2.of_agree_below (by omega) storeFrame
        have tailStored : ∀ r ∈ qs, r.StoredBelow nextMemory (output + 1) := by
          intro r member
          have old := stored r (List.mem_cons_of_mem _ member)
          exact ⟨(storeFrame r.rentalCell old.2.2.1).trans old.1,
            (storeFrame r.openingCell old.2.2.2).trans old.2.1,
            Nat.lt_succ_of_lt old.2.2.1, Nat.lt_succ_of_lt old.2.2.2⟩
        have tailFits : ∀ r ∈ qs, r.Fits w labels := fun r member => fits r (List.mem_cons_of_mem _ member)
        refine runs_seq_call_le induction (vs := [input + 4, qs.length, recoveryEnd, M, output + 1])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState,
            show 1 < 2 ^ w by omega, tailCountWord]) (by wram_words) ?_ ?_
        · exact ⟨input + 4, recoveryEnd, output + 1, rfl, tailAt, by omega, positive,
            by omega, nextTable,
            by change nextMemory (recoveryEnd - 1) + 2 * n ≤ output + 1; rw [trailer]; omega,
            tailStored, tailFits,
            by simp only [List.length_cons] at space; omega, smallWords⟩
        · intro returned finalMemory finalPos post
          change returned = output + 1 + qs.length ∧ ListAt finalMemory (output + 1) (outputWords M labels qs) ∧
            (∀ address, address < output + 1 ∨ output + 1 + qs.length ≤ address → finalMemory address = nextMemory address) at post
          obtain ⟨returned_eq, tailOutput, frame⟩ := post
          have returnedWord : returned < 2 ^ w := by simp only [List.length_cons] at space; omega
          refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
          · change returned = output + (q :: qs).length ∧ ListAt finalMemory output (outputWords M labels (q :: qs)) ∧
              ∀ address, address < output ∨ output + (q :: qs).length ≤ address → finalMemory address = mem address
            refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
            · change ListAt finalMemory output (q.price M labels :: outputWords M labels qs)
              rw [listAt_cons]
              refine ⟨?_, tailOutput⟩
              rw [frame output (Or.inl (by omega))]
              change Function.update mem output price output = q.price M labels
              rw [Function.update_self]
              exact price_eq
            · intro address outside
              simp only [List.length_cons] at outside
              rw [frame address (by omega)]
              exact Function.update_of_ne (by omega) _ _
          · simp only [contract, ExecutableStoredPrice.contract, List.length_cons, Expr.size_reg,
              Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
            omega

theorem program_meetsContract {n : ℕ} (w M : ℕ) (labels : Fin n → ℤ) (queries : List (Query n)) :
    MeetsContract w program 0 (contract w M labels queries) := meetsContract (hasAt_self (module 0)) M labels queries

end BuyAtBulkTight.Solver.ExecutablePriceArray

#print axioms BuyAtBulkTight.Solver.ExecutablePriceArray.meetsContract
