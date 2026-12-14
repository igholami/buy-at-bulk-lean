import BuyAtBulkTight.Solver.ExecutableRecordStore

set_option autoImplicit false

/-!
# Counted writes of an actual five-word graph arc

The procedure stores the native tail, head, capacity, sign and magnitude
words used by the upstream traversal graph layout. Every store is part of
the counted WordRAM execution, and all other memory is preserved.
-/

namespace BuyAtBulkTight.Solver.ExecutableArcStore

open WordRAM

/-- Arguments `[tail, head, capacity, sign, magnitude, output]`. -/
def body : Stmt :=
  .store (.reg 5) (.reg 0) ;;
  .store (.bin .add (.reg 5) (.const 1)) (.reg 1) ;;
  .store (.bin .add (.reg 5) (.const 2)) (.reg 2) ;;
  .store (.bin .add (.reg 5) (.const 3)) (.reg 3) ;;
  .store (.bin .add (.reg 5) (.const 4)) (.reg 4) ;;
  .ret (.bin .add (.reg 5) (.const 5))

def module : List Stmt := [body]

def contract (w tail head capacity sign magnitude : ℕ) : Contract where
  pre args _ := ∃ output, args = [tail, head, capacity, sign, magnitude, output] ∧ output + 5 < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 5 0 + 5 ∧ ListAt mem' (args.getD 5 0) [tail, head, capacity, sign, magnitude] ∧
    ∀ address, address < args.getD 5 0 ∨ args.getD 5 0 + 5 ≤ address → mem' address = mem address
  cost _ _ := 70

theorem module_noRand : ∀ statement ∈ module, statement.NoRand := by
  intro statement member
  have same : statement = body := by simpa only [module, List.mem_singleton] using member
  subst statement
  simp only [body, Stmt.NoRand, and_self]

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b module) (tail head capacity sign magnitude : ℕ) :
    MeetsContract w host b (contract w tail head capacity sign magnitude) := by
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨output, rfl, space⟩ := pre
  have tailWord : tail < 2 ^ w := words tail (by simp)
  have headWord : head < 2 ^ w := words head (by simp)
  have capacityWord : capacity < 2 ^ w := words capacity (by simp)
  have signWord : sign < 2 ^ w := words sign (by simp)
  have magnitudeWord : magnitude < 2 ^ w := words magnitude (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have constant1Word : 1 < 2 ^ w := by omega
  have constant2Word : 2 < 2 ^ w := by omega
  have constant3Word : 3 < 2 ^ w := by omega
  have constant4Word : 4 < 2 ^ w := by omega
  have constant5Word : 5 < 2 ^ w := by omega
  have address1Word : output + 1 < 2 ^ w := by omega
  have address2Word : output + 2 < 2 ^ w := by omega
  have address3Word : output + 3 < 2 ^ w := by omega
  have address4Word : output + 4 < 2 ^ w := by omega
  apply runs_start_le
  unfold body
  refine runs_seq_store_le (x := output) (v := tail) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := output + 1) (v := head) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := output + 2) (v := capacity) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := output + 3) (v := sign) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := output + 4) (v := magnitude) (by eval_expr) (by eval_expr) ?_
  let finalMemory := (Function.update (Function.update (Function.update (Function.update (Function.update mem (output) tail) (output + 1) head) (output + 2) capacity) (output + 3) sign) (output + 4) magnitude)
  refine runs_ret_le (v := output + 5) (by eval_expr) ?_ ?_
  · change output + 5 = output + 5 ∧ ListAt finalMemory output [tail, head, capacity, sign, magnitude] ∧
      ∀ address, address < output ∨ output + 5 ≤ address → finalMemory address = mem address
    refine ⟨rfl, ?_, ?_⟩
    · rw [listAt_cons, listAt_cons, listAt_cons, listAt_cons, listAt_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, listAt_nil _ _⟩
      · change finalMemory (output) = tail
        dsimp only [finalMemory]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · change finalMemory (output + 1) = head
        dsimp only [finalMemory]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · change finalMemory (output + 2) = capacity
        dsimp only [finalMemory]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · change finalMemory (output + 3) = sign
        dsimp only [finalMemory]
        rw [Function.update_of_ne (by omega), Function.update_self]
      · change finalMemory (output + 4) = magnitude
        dsimp only [finalMemory]
        rw [Function.update_self]
    · intro address outside
      dsimp only [finalMemory]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · simp only [contract, Expr.size_reg, Expr.size_bin, Expr.size_const]
    norm_num

end BuyAtBulkTight.Solver.ExecutableArcStore

#print axioms BuyAtBulkTight.Solver.ExecutableArcStore.meetsContract
