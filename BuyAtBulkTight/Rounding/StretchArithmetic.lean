import BuyAtBulkTight.Rounding.ParameterArithmetic

/-! The spanner stretch formulas evaluated at the rounding parameters. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulkTight.Spanner.TreeFamily

theorem pathStretch_two_bound (N : ℕ) (H : ℝ) (hN : 0 < N)
    (hlog : Real.log (N : ℝ) / Real.log 2 ≤ H - 3 / 2) :
    pathStretch 2 N ≤ 18 + (248 / 9 : ℝ) * (H - 3 / 2) := by
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlognonneg : 0 ≤ Real.log (N : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hNreal) (Real.log_pos (by norm_num)).le
  have hphi := mul_le_mul_of_nonneg_left log_two_div_log_goldenRatio_le hlognonneg
  have hid : (Real.log (N : ℝ) / Real.log 2) *
      (Real.log 2 / Real.log Real.goldenRatio) = Real.log (N : ℝ) / Real.log Real.goldenRatio := by
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      (Real.log_pos Real.one_lt_goldenRatio).ne']
  rw [hid] at hphi
  unfold pathStretch
  nlinarith

theorem weightedPathStretch_three_bound (N : ℕ) (H : ℝ) (hN : 0 < N)
    (hlog : Real.log (N : ℝ) / Real.log 2 ≤ H - 3 / 2) :
    weightedPathStretch 3 N ≤ 18 + (3623 / 200 : ℝ) * (H - 3 / 2) := by
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlognonneg : 0 ≤ Real.log (N : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hNreal) (Real.log_pos (by norm_num)).le
  have hthree := mul_le_mul_of_nonneg_left log_two_div_log_three_le hlognonneg
  have hid : (Real.log (N : ℝ) / Real.log 2) * (Real.log 2 / Real.log 3) =
      Real.log (N : ℝ) / Real.log 3 := by
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  rw [hid] at hthree
  unfold weightedPathStretch
  have hcoeff := mul_le_mul_of_nonneg_right weighted_coefficient_rational hlognonneg
  nlinarith

theorem pathStretch_two_bound_all (N : ℕ) (H : ℝ) (hH : 3 ≤ H)
    (hlog : Real.log (N : ℝ) / Real.log 2 ≤ H - 3 / 2) :
    pathStretch 2 N ≤ 18 + (248 / 9 : ℝ) * (H - 3 / 2) := by
  by_cases hN : N = 0
  · subst N
    simp only [pathStretch, Nat.cast_zero, Real.log_zero, zero_div, mul_zero, add_zero]
    linarith
  · exact pathStretch_two_bound N H (Nat.pos_of_ne_zero hN) hlog

theorem weightedPathStretch_three_bound_all (N : ℕ) (H : ℝ) (hH : 3 ≤ H)
    (hlog : Real.log (N : ℝ) / Real.log 2 ≤ H - 3 / 2) :
    weightedPathStretch 3 N ≤ 18 + (3623 / 200 : ℝ) * (H - 3 / 2) := by
  by_cases hN : N = 0
  · subst N
    simp only [weightedPathStretch, Nat.cast_zero, Real.log_zero, zero_div, mul_zero, add_zero]
    linarith
  · exact weightedPathStretch_three_bound N H (Nat.pos_of_ne_zero hN) hlog

end BuyAtBulkTight.Rounding
