import BuyAtBulkTight.Solver.ExecutableInputLayout

set_option autoImplicit false

/-!
# Counted writes of fixed three-word field records

This primitive is used by graph-specific input construction. The record's
three values are actual machine arguments; the procedure writes them in
order and returns the next address, preserving all other memory.
-/

namespace BuyAtBulkTight.Solver.ExecutableRecordStore

open WordRAM

/-- Arguments `[first, second, third, output]`. -/
def body : Stmt :=
  .store (.reg 3) (.reg 0) ;;
  .store (.bin .add (.reg 3) (.const 1)) (.reg 1) ;;
  .store (.bin .add (.reg 3) (.const 2)) (.reg 2) ;;
  .ret (.bin .add (.reg 3) (.const 3))

def module : List Stmt := [body]

def contract (w first second third : ℕ) : Contract where
  pre args _ := ∃ output, args = [first, second, third, output] ∧ output + 3 < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 3 0 + 3 ∧ ListAt mem' (args.getD 3 0) [first, second, third] ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + 3 ≤ address → mem' address = mem address
  cost _ _ := 40

theorem module_noRand : ∀ statement ∈ module, statement.NoRand := by
  intro statement member
  have same : statement = body := by simpa only [module, List.mem_singleton] using member
  subst statement
  simp only [body, Stmt.NoRand, and_self]

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b module) (first second third : ℕ) :
    MeetsContract w host b (contract w first second third) := by
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨output, rfl, space⟩ := pre
  have firstWord : first < 2 ^ w := words first (by simp)
  have secondWord : second < 2 ^ w := words second (by simp)
  have thirdWord : third < 2 ^ w := words third (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have oneWord : 1 < 2 ^ w := by omega
  have twoWord : 2 < 2 ^ w := by omega
  have threeWord : 3 < 2 ^ w := by omega
  have nextWord : output + 1 < 2 ^ w := by omega
  have nextNextWord : output + 2 < 2 ^ w := by omega
  apply runs_start_le
  unfold body
  refine runs_seq_store_le (x := output) (v := first) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := output + 1) (v := second) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := output + 2) (v := third) (by eval_expr) (by eval_expr) ?_
  let finalMemory := Function.update
    (Function.update (Function.update mem output first) (output + 1) second) (output + 2) third
  refine runs_ret_le (v := output + 3) (by eval_expr) ?_ ?_
  · change output + 3 = output + 3 ∧ ListAt finalMemory output [first, second, third] ∧
      ∀ address, address < output ∨ output + 3 ≤ address → finalMemory address = mem address
    refine ⟨rfl, ?_, ?_⟩
    · rw [listAt_cons, listAt_cons, listAt_cons]
      refine ⟨?_, ?_, ?_, listAt_nil _ _⟩
      · dsimp only [finalMemory]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · dsimp only [finalMemory]
        rw [Function.update_of_ne (by omega), Function.update_self]
      · change finalMemory (output + 2) = third
        exact Function.update_self _ _ _
    · intro address outside
      dsimp only [finalMemory]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  · simp only [contract, Expr.size_reg, Expr.size_bin, Expr.size_const]
    norm_num

end BuyAtBulkTight.Solver.ExecutableRecordStore

#print axioms BuyAtBulkTight.Solver.ExecutableRecordStore.meetsContract
