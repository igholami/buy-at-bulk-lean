import BuyAtBulkTight.Solver.SequentialIntegerUpdates
import BuyAtBulkTight.Solver.ExecutableRecordStore

set_option autoImplicit false

/-!
# Exact integer opening update as a fixed WordRAM procedure

This procedure implements the already proved grid numerator update. It
uses the supplied integer buying cost and supplied returned masked price;
it does not make a second oracle query. The zero-buying branch leaves the
opening numerator unchanged.
-/

namespace BuyAtBulkTight.Solver.ExecutableOpeningUpdate

open WordRAM MinCostFlow.Scaling.Machine Sequential.IntegerUpdates

/-- Overflow conditions for the two computed products and ceiling sum. -/
def Fits (w K opening buying price : ℕ) : Prop :=
  1 < 2 ^ w ∧ K * buying + price < 2 ^ w ∧
    opening * (K * buying + price) + K * buying < 2 ^ w

/-- Arguments `[K, opening, buying, price]`. -/
def body : Stmt :=
  .cond (.bin .eq (.reg 2) (.const 0)) (.ret (.reg 1))
    (.assign 4 (.bin .mul (.reg 0) (.reg 2)) ;;
     .assign 5 (.bin .add (.reg 4) (.reg 3)) ;;
     .assign 6 (.bin .mul (.reg 1) (.reg 5)) ;;
     .assign 7 (.bin .add (.reg 6) (.reg 4)) ;;
     .ret (.bin .div (.bin .sub (.reg 7) (.const 1)) (.reg 4)))

def module : List Stmt := [body]
def program : Program := ⟨module⟩

def contract (w K opening buying price : ℕ) : Contract where
  pre args _ := args = [K, opening, buying, price] ∧ Fits w K opening buying price
  post _ mem returned mem' := returned = updateNumerator K opening buying price ∧ mem' = mem
  cost _ _ := 200

theorem value_word {w K opening buying price : ℕ} (openingWord : opening < 2 ^ w)
    (fits : Fits w K opening buying price) : updateNumerator K opening buying price < 2 ^ w := by
  unfold updateNumerator
  split_ifs
  · exact openingWord
  · exact (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ _).trans_lt fits.2.2)

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b module)
    (K opening buying price : ℕ) : MeetsContract w host b (contract w K opening buying price) := by
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨rfl, oneWord, sumWord, numeratorWord⟩ := pre
  have openingWord : opening < 2 ^ w := words opening (by simp)
  have KWord : K < 2 ^ w := words K (by simp)
  have buyingWord : buying < 2 ^ w := words buying (by simp)
  have priceWord : price < 2 ^ w := words price (by simp)
  have divisorWord : K * buying < 2 ^ w := by omega
  have productWord : opening * (K * buying + price) < 2 ^ w := by omega
  have ceilingWord : opening * (K * buying + price) + K * buying - 1 < 2 ^ w := by omega
  have answerWord := value_word openingWord ⟨oneWord, sumWord, numeratorWord⟩
  apply runs_start_le
  unfold body
  wram_step
  · refine runs_ret_le (v := opening) (by eval_expr) ?_ ?_
    · refine ⟨?_, rfl⟩
      change opening = updateNumerator K opening buying price
      simp only [updateNumerator, hcond, ↓reduceIte]
    · simp only [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      omega
  · refine runs_seq_assign_le (v := K * buying) (by eval_expr) ?_
    refine runs_seq_assign_le (v := K * buying + price) (by eval_expr) ?_
    refine runs_seq_assign_le (v := opening * (K * buying + price)) (by eval_expr) ?_
    refine runs_seq_assign_le (v := opening * (K * buying + price) + K * buying) (by eval_expr) ?_
    have answer : updateNumerator K opening buying price =
        (opening * (K * buying + price) + K * buying - 1) / (K * buying) := by
      simp only [updateNumerator, hcond, ↓reduceIte, ceilDiv]
    refine runs_ret_le (v := updateNumerator K opening buying price) ?_ ?_ ?_
    · rw [answer]
      have resultWord : (opening * (K * buying + price) + K * buying - 1) / (K * buying) < 2 ^ w := by
        rw [← answer]; exact answerWord
      eval_expr
    · exact ⟨rfl, rfl⟩
    · simp only [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      omega

theorem program_meetsContract (w K opening buying price : ℕ) :
    MeetsContract w program 0 (contract w K opening buying price) :=
  meetsContract (hasAt_self module) K opening buying price

end BuyAtBulkTight.Solver.ExecutableOpeningUpdate

#print axioms BuyAtBulkTight.Solver.ExecutableOpeningUpdate.meetsContract
