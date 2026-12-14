import BuyAtBulkTight.Solver.SequentialIntegerUpdates
import BuyAtBulkTight.Solver.ExecutableRecordStore

set_option autoImplicit false

/-! The exact between-sweep discount of one stored grid numerator. -/

namespace BuyAtBulkTight.Solver.ExecutableOpeningDiscount

open WordRAM MinCostFlow.Scaling.Machine Sequential.IntegerUpdates

def Fits (w K opening : ℕ) : Prop := 1 < 2 ^ w ∧ opening * (K - 1) + K < 2 ^ w

/-- Arguments `[K,opening]`. -/
def body : Stmt :=
  .assign 2 (.bin .sub (.reg 0) (.const 1)) ;;
  .assign 3 (.bin .mul (.reg 1) (.reg 2)) ;;
  .assign 4 (.bin .add (.reg 3) (.reg 0)) ;;
  .ret (.bin .div (.bin .sub (.reg 4) (.const 1)) (.reg 0))

def module : List Stmt := [body]
def program : Program := ⟨module⟩

def contract (w K opening : ℕ) : Contract where
  pre args _ := args = [K, opening] ∧ Fits w K opening
  post _ mem returned mem' := returned = discountNumerator K opening ∧ mem' = mem
  cost _ _ := 100

theorem value_word {w K opening : ℕ} (fits : Fits w K opening) :
    discountNumerator K opening < 2 ^ w :=
  (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ _).trans_lt fits.2)

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b module) (K opening : ℕ) :
    MeetsContract w host b (contract w K opening) := by
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨rfl, oneWord, totalWord⟩ := pre
  have KWord : K < 2 ^ w := words K (by simp)
  have openingWord : opening < 2 ^ w := words opening (by simp)
  have factorWord : K - 1 < 2 ^ w := (Nat.sub_le _ _).trans_lt KWord
  have productWord : opening * (K - 1) < 2 ^ w := by omega
  have ceilingWord : opening * (K - 1) + K - 1 < 2 ^ w := by omega
  have resultWord : (opening * (K - 1) + K - 1) / K < 2 ^ w :=
    (Nat.div_le_self _ _).trans_lt ceilingWord
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := K - 1) (by eval_expr) ?_
  refine runs_seq_assign_le (v := opening * (K - 1)) (by eval_expr) ?_
  refine runs_seq_assign_le (v := opening * (K - 1) + K) (by eval_expr) ?_
  refine runs_ret_le (v := discountNumerator K opening) ?_ ⟨rfl, rfl⟩ ?_
  · change _ = some ((opening * (K - 1) + K - 1) / K)
    eval_expr
  · simp only [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
    omega

theorem program_meetsContract (w K opening : ℕ) :
    MeetsContract w program 0 (contract w K opening) := meetsContract (hasAt_self module) K opening

end BuyAtBulkTight.Solver.ExecutableOpeningDiscount

#print axioms BuyAtBulkTight.Solver.ExecutableOpeningDiscount.meetsContract
