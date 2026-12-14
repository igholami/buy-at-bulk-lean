import BuyAtBulkTight.Solver.ExecutableSequentialRequest

set_option autoImplicit false

/-! A fixed read-only WordRAM scan computes one resource's buying maximum
and sum of request rental charges from saved arc arrays. -/

namespace BuyAtBulkTight.Solver.ExecutableCostColumn

open WordRAM MinCostFlow.Scaling.Machine

structure Item where
  flow : ℕ
  rental : ℕ
  first : ℕ
  second : ℕ
  rate : ℕ

def Item.amount (item : Item) : ℕ := item.first + item.second

def Item.Stored (item : Item) (w vertex : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem (item.flow + 2 * vertex) = item.first ∧ mem (item.flow + (2 * vertex + 1)) = item.second ∧
  mem (item.rental + vertex) = item.rate ∧ item.flow + (2 * vertex + 1) < 2 ^ w ∧
  item.rental + vertex < 2 ^ w ∧ item.amount < 2 ^ w ∧ item.rate < 2 ^ w

def rentalTable (mem : ℕ → ℕ) (base : ℕ) : List Item → Prop
  | [] => True
  | item :: items => mem (base + 4) = item.rental ∧ rentalTable mem (base + 6) items

def largestAmount (items : List Item) : ℕ := (items.map Item.amount).foldr max 0
def rentalTotal (items : List Item) : ℕ := (items.map (fun item => item.rate * item.amount)).sum

def value (buying largest total : ℕ) (items : List Item) : ℕ :=
  buying * max largest (largestAmount items) + total + rentalTotal items

theorem value_nil (buying largest total : ℕ) : value buying largest total [] = buying * largest + total := by
  simp [value, largestAmount, rentalTotal]

theorem value_cons (buying largest total : ℕ) (item : Item) (items : List Item) :
    value buying largest total (item :: items) =
      value buying (max largest item.amount) (total + item.rate * item.amount) items := by
  simp only [value, largestAmount, rentalTotal, List.map_cons, List.foldr_cons, List.sum_cons, max_assoc]
  omega

theorem total_le_value (buying largest total : ℕ) (items : List Item) : total ≤ value buying largest total items :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

/-- Arguments `[flowTable,requestRecords,count,vertex,buying,largest,total]`. -/
def body (self : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 2) (.const 0)) (.ret (.bin .add (.bin .mul (.reg 4) (.reg 5)) (.reg 6)))
    (.assign 7 (.load (.reg 0)) ;;
     .assign 8 (.load (.bin .add (.reg 1) (.const 4))) ;;
     .assign 9 (.load (.bin .add (.reg 7) (.bin .mul (.const 2) (.reg 3)))) ;;
     .assign 10 (.load (.bin .add (.reg 7) (.bin .add (.bin .mul (.const 2) (.reg 3)) (.const 1)))) ;;
     .assign 11 (.load (.bin .add (.reg 8) (.reg 3))) ;;
     .assign 12 (.bin .add (.reg 9) (.reg 10)) ;;
     .assign 13 (.bin .add (.reg 5) (.bin .sub (.reg 12) (.reg 5))) ;;
     .assign 14 (.bin .add (.reg 6) (.bin .mul (.reg 11) (.reg 12))) ;;
     .call 15 self [.bin .add (.reg 0) (.const 1), .bin .add (.reg 1) (.const 6),
       .bin .sub (.reg 2) (.const 1), .reg 3, .reg 4, .reg 13, .reg 14] ;;
     .ret (.reg 15))

def module (b : ℕ) : List Stmt := [body b]
def program : Program := ⟨module 0⟩

def contract (w vertex buying largest total : ℕ) (items : List Item) : Contract where
  pre args mem := ∃ flows records,
    args = [flows, records, items.length, vertex, buying, largest, total] ∧
    ListAt mem flows (items.map Item.flow) ∧ rentalTable mem records items ∧
    flows + items.length < 2 ^ w ∧ records + 6 * items.length < 2 ^ w ∧ 6 < 2 ^ w ∧
    (∀ item ∈ items, item.Stored w vertex mem) ∧ value buying largest total items < 2 ^ w
  post _ before returned after := returned = value buying largest total items ∧ after = before
  cost _ _ := 450 * items.length + 60

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module b))
    (vertex buying largest total : ℕ) (items : List Item) :
    MeetsContract w host b (contract w vertex buying largest total items) := by
  induction items generalizing largest total with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨flows, records, rfl, _, _, _, _, smallWords, _, fits⟩ := pre
      have buyingWord : buying < 2 ^ w := words buying (by simp)
      have largestWord : largest < 2 ^ w := words largest (by simp)
      have totalWord : total < 2 ^ w := words total (by simp)
      rw [value_nil] at fits
      have productWord : buying * largest < 2 ^ w := (Nat.le_add_right _ _).trans_lt fits
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := buying * largest + total) (by eval_expr) ⟨(value_nil _ _ _).symm, rfl⟩ ?_
        simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons item items induction =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨flows, records, rfl, flowAt, rentalAt, flowSpace, recordSpace, smallWords, stored, fits⟩ := pre
      have flowWord : flows < 2 ^ w := words flows (by simp)
      have recordWord : records < 2 ^ w := words records (by simp)
      have countWord : items.length + 1 < 2 ^ w := words _ (by simp)
      have vertexWord : vertex < 2 ^ w := words vertex (by simp)
      have buyingWord : buying < 2 ^ w := words buying (by simp)
      have largestWord : largest < 2 ^ w := words largest (by simp)
      have totalWord : total < 2 ^ w := words total (by simp)
      have tailCountWord : items.length < 2 ^ w := by omega
      have flowsNextWord : flows + 1 < 2 ^ w := by simp only [List.length_cons] at flowSpace; omega
      have recordsNextWord : records + 6 < 2 ^ w := by simp only [List.length_cons] at recordSpace; omega
      have rentalCellWord : records + 4 < 2 ^ w := by omega
      obtain ⟨firstAt, secondAt, rateAt, arcAddressWord, rentalAddressWord, amountWord, rateWord⟩ :=
        stored item List.mem_cons_self
      have firstWord : item.first < 2 ^ w := (Nat.le_add_right _ _).trans_lt amountWord
      have secondWord : item.second < 2 ^ w := (Nat.le_add_left _ _).trans_lt amountWord
      have flowPointerWord : item.flow < 2 ^ w := by omega
      have rentalPointerWord : item.rental < 2 ^ w := by omega
      have twiceWord : 2 * vertex < 2 ^ w := by omega
      have secondOffsetWord : 2 * vertex + 1 < 2 ^ w := by omega
      have firstAddressWord : item.flow + 2 * vertex < 2 ^ w := by omega
      obtain ⟨flowPointerAt, tailFlows⟩ := listAt_cons.mp flowAt
      obtain ⟨rentalPointerAt, tailRentals⟩ := rentalAt
      have maxEquation : max largest item.amount = largest + (item.amount - largest) := by omega
      have maxWord : max largest item.amount < 2 ^ w := max_lt largestWord amountWord
      have differenceWord : item.amount - largest < 2 ^ w := (Nat.sub_le _ _).trans_lt amountWord
      have nextFits : value buying (max largest item.amount) (total + item.rate * item.amount) items < 2 ^ w := by
        rwa [value_cons] at fits
      have nextTotalWord : total + item.rate * item.amount < 2 ^ w :=
        (total_le_value _ _ _ _).trans_lt nextFits
      have productWord : item.rate * item.amount < 2 ^ w := (Nat.le_add_left _ _).trans_lt nextTotalWord
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := item.flow) (by eval_expr) ?_
        refine runs_seq_assign_le (v := item.rental) (by eval_expr) ?_
        refine runs_seq_assign_le (v := item.first) (by eval_expr) ?_
        refine runs_seq_assign_le (v := item.second) (by eval_expr) ?_
        refine runs_seq_assign_le (v := item.rate) (by eval_expr) ?_
        refine runs_seq_assign_le (v := item.amount) (by change _ = some (item.first + item.second); eval_expr) ?_
        refine runs_seq_assign_le (v := max largest item.amount) (by rw [maxEquation]; eval_expr) ?_
        refine runs_seq_assign_le (v := total + item.rate * item.amount) (by eval_expr) ?_
        refine runs_seq_call_le (induction (max largest item.amount) (total + item.rate * item.amount))
          (vs := [flows + 1, records + 6, items.length, vertex, buying,
            max largest item.amount, total + item.rate * item.amount])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
          (by wram_words) ?_ ?_
        · refine ⟨flows + 1, records + 6, rfl, tailFlows, tailRentals, ?_, ?_, smallWords,
            fun other member => stored other (List.mem_cons_of_mem item member), nextFits⟩
          · simp only [List.length_cons] at flowSpace
            omega
          · simp only [List.length_cons] at recordSpace
            omega
        · intro returned finalMemory finalPos post
          obtain ⟨returnedEq, memoryEq⟩ := post
          subst finalMemory
          have returnedWord : returned < 2 ^ w := by rw [returnedEq]; exact nextFits
          refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
          · exact ⟨returnedEq.trans (value_cons buying largest total item items).symm, rfl⟩
          · simp only [contract, List.length_cons, Expr.size_reg, Expr.size_bin, Expr.size_load,
              Expr.size_const, argsSize_cons, argsSize_nil]
            omega

end BuyAtBulkTight.Solver.ExecutableCostColumn

#print axioms BuyAtBulkTight.Solver.ExecutableCostColumn.meetsContract
