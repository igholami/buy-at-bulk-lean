import BuyAtBulkTight.LowerBound.UnitReplicationCounts
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit absolute constants for the replicated count's logarithmic growth. -/

set_option autoImplicit false
namespace BuyAtBulkTight.LowerBound.EdgeGap

theorem chosen_unitRequest_log_bounds (m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ) * Real.log m ≤ Real.log (unitRequestCount m (m * m)) ∧
      Real.log (unitRequestCount m (m * m)) ≤ 3 * m * Real.log m := by
  have mr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0 : ℝ) < m := by linarith
  have logNonnegative : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have logTwo : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have logOrder : Real.log (2 : ℝ) ≤ Real.log m := Real.log_le_log (by norm_num) mr
  have bounds := unitRequestCount_bounds m (m * m) (by omega) (by nlinarith)
  have lower : (2 * ((m : ℝ) * m)) ^ (m - 1) ≤ unitRequestCount m (m * m) := by
    exact_mod_cast bounds.1
  have upper : (unitRequestCount m (m * m) : ℝ) ≤ 2 * (2 * ((m : ℝ) * m)) ^ (m - 1) := by
    exact_mod_cast bounds.2
  have countPositive : (0 : ℝ) < unitRequestCount m (m * m) := by
    exact_mod_cast chosen_unitRequestCount_positive m hm
  have logLower := Real.log_le_log (by positivity : (0 : ℝ) <
    (2 * ((m : ℝ) * m)) ^ (m - 1)) lower
  have logUpper := Real.log_le_log countPositive upper
  have logarithm : Real.log (2 * ((m : ℝ) * m)) = Real.log 2 + 2 * Real.log m := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul mp.ne' mp.ne']
    ring
  rw [Real.log_pow, logarithm, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at logLower
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, logarithm,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at logUpper
  have first : 2 * Real.log m ≤ (m : ℝ) * Real.log m :=
    mul_le_mul_of_nonneg_right mr logNonnegative
  have second : 0 ≤ ((m : ℝ) - 1) * Real.log 2 :=
    mul_nonneg (by linarith) logTwo
  have third := mul_le_mul_of_nonneg_left logOrder (show 0 ≤ (m : ℝ) by positivity)
  constructor <;> nlinarith

theorem chosen_unitRequest_loglog_positive (m : ℕ) (hm : 4 ≤ m) :
    0 < Real.log (Real.log (unitRequestCount m (m * m))) := by
  have mr : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have mpos : (0 : ℝ) < m := by linarith
  have logOne : 1 ≤ Real.log m := by
    have exple : Real.exp 1 ≤ (m : ℝ) := Real.exp_one_lt_three.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) exple
  have lower := (chosen_unitRequest_log_bounds m (by omega)).1
  have grow := mul_le_mul_of_nonneg_left logOne mpos.le
  apply Real.log_pos
  nlinarith

theorem chosen_unitRequest_log_ratio (m : ℕ) (hm : 4 ≤ m) :
    Real.log (unitRequestCount m (m * m)) /
      Real.log (Real.log (unitRequestCount m (m * m))) ≤ 3 * m := by
  have mr : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have mpos : (0 : ℝ) < m := by linarith
  have logOne : 1 ≤ Real.log m := by
    have exple : Real.exp 1 ≤ (m : ℝ) := Real.exp_one_lt_three.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) exple
  have bounds := chosen_unitRequest_log_bounds m (by omega)
  have grow := mul_le_mul_of_nonneg_left logOne mpos.le
  have below : (m : ℝ) ≤ Real.log (unitRequestCount m (m * m)) := by nlinarith
  have denominator := Real.log_le_log mpos below
  apply (div_le_iff₀ (chosen_unitRequest_loglog_positive m hm)).mpr
  exact bounds.2.trans (mul_le_mul_of_nonneg_left denominator (by positivity))

/-- The old finite gap estimate has the paper's logarithmic order after
literal replication; subsequent perturbation can spend an absolute factor. -/
theorem chosen_replication_log_gap (m : ℕ) (hm : 4 ≤ m) :
    (1 / 24 : ℝ) * (Real.log (unitRequestCount m (m * m)) /
      Real.log (Real.log (unitRequestCount m (m * m)))) ≤ (m : ℝ) / 4 - 1 / 2 := by
  have ratio := chosen_unitRequest_log_ratio m hm
  have mr : (4 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.chosen_unitRequest_log_bounds
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.chosen_replication_log_gap
