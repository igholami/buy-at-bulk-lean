import BuyAtBulkTight.Solver.ExecutableCostColumn

set_option autoImplicit false

/-! The outer read-only resource scan sums the actual buying-maximum and
rental contribution computed by the checked request-column procedure. -/

namespace BuyAtBulkTight.Solver.ExecutableCostColumns

open WordRAM MinCostFlow.Scaling.Machine

structure Column where
  buying : ℕ
  items : List ExecutableCostColumn.Item

def Column.value (column : Column) : ℕ := ExecutableCostColumn.value column.buying 0 0 column.items

def value (columns : List Column) : ℕ := (columns.map Column.value).sum

def Stored (w requests flows records : ℕ) (mem : ℕ → ℕ) (vertex coefficient : ℕ) : List Column → Prop
  | [] => True
  | column :: columns => column.items.length = requests ∧
      ListAt mem flows (column.items.map ExecutableCostColumn.Item.flow) ∧
      ExecutableCostColumn.rentalTable mem records column.items ∧
      (∀ item ∈ column.items, item.Stored w vertex mem) ∧
      mem (coefficient + 1) = column.buying ∧ column.buying < 2 ^ w ∧
      Stored w requests flows records mem (vertex + 1) (coefficient + 3) columns

/-- Arguments `[flowTable,requestRecords,h,vertex,count,coefficients,total]`. -/
def body (self columnCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 4) (.const 0)) (.ret (.reg 6))
    (.assign 7 (.load (.bin .add (.reg 5) (.const 1))) ;;
     .call 8 columnCall [.reg 0, .reg 1, .reg 2, .reg 3, .reg 7, .const 0, .const 0] ;;
     .call 9 self [.reg 0, .reg 1, .reg 2, .bin .add (.reg 3) (.const 1),
       .bin .sub (.reg 4) (.const 1), .bin .add (.reg 5) (.const 3), .bin .add (.reg 6) (.reg 8)] ;;
     .ret (.reg 9))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableCostColumn.module (b + 1)
def program : Program := ⟨module 0⟩

def contract (w requests vertex total : ℕ) (columns : List Column) : Contract where
  pre args mem := ∃ flows records coefficient,
    args = [flows, records, requests, vertex, columns.length, coefficient, total] ∧
    Stored w requests flows records mem vertex coefficient columns ∧
    flows + requests < 2 ^ w ∧ records + 6 * requests < 2 ^ w ∧
    vertex + columns.length < 2 ^ w ∧ coefficient + 3 * columns.length < 2 ^ w ∧
    6 < 2 ^ w ∧ total + value columns < 2 ^ w
  post _ before returned after := returned = total + value columns ∧ after = before
  cost _ _ := (450 * requests + 250) * columns.length + 40

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module b))
    (requests vertex total : ℕ) (columns : List Column) :
    MeetsContract w host b (contract w requests vertex total columns) := by
  induction columns generalizing vertex total with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨flows, records, coefficient, rfl, _, _, _, _, _, _, _⟩ := pre
      have totalWord : total < 2 ^ w := words total (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := total) (by eval_expr) ⟨rfl, rfl⟩ ?_
        simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons column columns induction =>
      have columnCall := ExecutableCostColumn.meetsContract (w := w) (hasAt_tail installed)
        vertex column.buying 0 0 column.items
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨flows, records, coefficient, rfl, stored, flowSpace, recordSpace, vertexSpace,
        coefficientSpace, smallWords, space⟩ := pre
      have flowsWord : flows < 2 ^ w := words flows (by simp)
      have recordsWord : records < 2 ^ w := words records (by simp)
      have requestsWord : requests < 2 ^ w := words requests (by simp)
      have vertexWord : vertex < 2 ^ w := words vertex (by simp)
      have countWord : columns.length + 1 < 2 ^ w := words _ (by simp)
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have totalWord : total < 2 ^ w := words total (by simp)
      have coefficientOneWord : coefficient + 1 < 2 ^ w := by simp only [List.length_cons] at coefficientSpace; omega
      have coefficientNextWord : coefficient + 3 < 2 ^ w := by simp only [List.length_cons] at coefficientSpace; omega
      have vertexNextWord : vertex + 1 < 2 ^ w := by simp only [List.length_cons] at vertexSpace; omega
      have tailCountWord : columns.length < 2 ^ w := by omega
      obtain ⟨itemsLength, flowAt, rentalsAt, itemsStored, buyingAt, buyingWord, tailStored⟩ := stored
      have headValueWord : column.value < 2 ^ w := by
        change total + (column.value + value columns) < 2 ^ w at space
        omega
      have nextSpace : total + column.value + value columns < 2 ^ w := by
        change total + (column.value + value columns) < 2 ^ w at space
        omega
      have nextTotalWord : total + column.value < 2 ^ w := (Nat.le_add_right _ _).trans_lt nextSpace
      have columnPre : (ExecutableCostColumn.contract w vertex column.buying 0 0 column.items).pre
          [flows, records, requests, vertex, column.buying, 0, 0] mem := by
        refine ⟨flows, records, by rw [itemsLength], flowAt, rentalsAt, by rwa [itemsLength],
          by rwa [itemsLength], smallWords, itemsStored, headValueWord⟩
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := column.buying) (by eval_expr) ?_
        refine runs_seq_call_le columnCall (vs := [flows, records, requests, vertex, column.buying, 0, 0])
          (by eval_expr) (by wram_words) columnPre ?_
        intro subtotal subtotalMemory subtotalPos subtotalPost
        obtain ⟨subtotalEq, memoryEq⟩ := subtotalPost
        subst subtotalMemory
        change subtotal = column.value at subtotalEq
        subst subtotal
        refine runs_seq_call_le (induction (vertex + 1) (total + column.value))
          (vs := [flows, records, requests, vertex + 1, columns.length, coefficient + 3, total + column.value])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
          (by wram_words) ?_ ?_
        · refine ⟨flows, records, coefficient + 3, rfl, tailStored, flowSpace, recordSpace,
            ?_, ?_, smallWords, nextSpace⟩
          · simp only [List.length_cons] at vertexSpace
            omega
          · simp only [List.length_cons] at coefficientSpace
            omega
        · intro returned finalMemory finalPos post
          obtain ⟨returnedEq, memoryEq⟩ := post
          subst finalMemory
          have returnedWord : returned < 2 ^ w := by rw [returnedEq]; exact nextSpace
          refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
          · refine ⟨?_, rfl⟩
            change returned = total + (column.value + value columns)
            change returned = total + column.value + value columns at returnedEq
            omega
          · simp only [contract, ExecutableCostColumn.contract, itemsLength, List.length_cons,
              Nat.mul_add, Nat.mul_one, Expr.size_reg, Expr.size_bin, Expr.size_load,
              Expr.size_const, argsSize_cons, argsSize_nil]
            omega

end BuyAtBulkTight.Solver.ExecutableCostColumns

#print axioms BuyAtBulkTight.Solver.ExecutableCostColumns.meetsContract
