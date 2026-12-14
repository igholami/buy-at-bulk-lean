import BuyAtBulkTight.Rounding.JointCharges
import BuyAtBulkTight.Spanner.TreeSpannerSpec

/-! Exact logarithmic comparisons and rational arithmetic for the
simultaneous and objective parameters. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulkTight.Spanner.TreeFamily

theorem goldenRatio_power13 : Real.goldenRatio ^ 13 = 233 * Real.goldenRatio + 144 := by
  have h0 := Real.goldenRatio_pow_sub_goldenRatio_pow 0
  have h1 := Real.goldenRatio_pow_sub_goldenRatio_pow 1
  have h2 := Real.goldenRatio_pow_sub_goldenRatio_pow 2
  have h3 := Real.goldenRatio_pow_sub_goldenRatio_pow 3
  have h4 := Real.goldenRatio_pow_sub_goldenRatio_pow 4
  have h5 := Real.goldenRatio_pow_sub_goldenRatio_pow 5
  have h6 := Real.goldenRatio_pow_sub_goldenRatio_pow 6
  have h7 := Real.goldenRatio_pow_sub_goldenRatio_pow 7
  have h8 := Real.goldenRatio_pow_sub_goldenRatio_pow 8
  have h9 := Real.goldenRatio_pow_sub_goldenRatio_pow 9
  have h10 := Real.goldenRatio_pow_sub_goldenRatio_pow 10
  have h11 := Real.goldenRatio_pow_sub_goldenRatio_pow 11
  norm_num only [Nat.reduceAdd, pow_zero, pow_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  linarith

theorem log_two_div_log_goldenRatio_le : Real.log 2 / Real.log Real.goldenRatio ≤ 13 / 9 := by
  have hφ : (8 / 5 : ℝ) < Real.goldenRatio := by
    by_contra hn
    have hle := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_right hle Real.goldenRatio_pos.le
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hp : (2 : ℝ) ^ 9 < Real.goldenRatio ^ 13 := by
    rw [goldenRatio_power13]
    norm_num
    linarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 9) hp.le
  rw [Real.log_pow, Real.log_pow] at hlog
  have hφlog : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  apply (div_le_iff₀ hφlog).mpr
  norm_num at hlog ⊢
  linarith

theorem log_two_div_log_three_le : Real.log 2 / Real.log 3 ≤ 12 / 19 := by
  have hp : (2 : ℝ) ^ 19 ≤ 3 ^ 12 := by norm_num
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 19) hp
  rw [Real.log_pow, Real.log_pow] at hlog
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mpr
  norm_num at hlog ⊢
  linarith

theorem mean_shift_coefficient_le : 5 / Real.log 6 ≤ (45 / 16 : ℝ) := by
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    convert Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0) using 1
    norm_num
  have hpos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hpos).mpr
  rw [hlog6]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

theorem log_retention_ratio_le : Real.log (51 / 13 : ℝ) ≤ 1367 / 1000 := by
  have hspos : 0 < Real.sqrt (51 / 52 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 51 / 52 by norm_num)
  have hsbound : Real.sqrt (51 / 52 : ℝ) ≤ (49517 / 50000 : ℝ) := by nlinarith
  have hlog := Real.log_le_sub_one_of_pos hspos
  have hid : Real.log (51 / 52 : ℝ) = 2 * Real.log (Real.sqrt (51 / 52 : ℝ)) := by
    calc
      Real.log (51 / 52 : ℝ) = Real.log (Real.sqrt (51 / 52 : ℝ) ^ 2) :=
        congrArg Real.log hsq.symm
      _ = 2 * Real.log (Real.sqrt (51 / 52 : ℝ)) := by rw [Real.log_pow]; norm_num
  have hratio : Real.log (51 / 13 : ℝ) = 2 * Real.log 2 + Real.log (51 / 52 : ℝ) := by
    have hm := Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (51 / 52 : ℝ) ≠ 0)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 2 using 1 <;> norm_num
    norm_num at hm
    rw [h4] at hm
    exact hm
  rw [hratio, hid]
  linarith [Real.log_two_lt_d9]

theorem objective_buying_coefficient :
    (149 / 4 : ℝ) * (51 / 38) * Real.log (51 / 13 : ℝ) ≤ 342 / 5 := by
  have h := log_retention_ratio_le
  linarith

theorem objective_rental_coefficient : (1019 / 20 : ℝ) * (51 / 38) ≤ 342 / 5 := by norm_num

theorem simultaneous_buying_coefficient : (53 : ℝ) * (25 / 11) ≤ 603 / 5 := by norm_num

theorem simultaneous_length_coefficient :
    (49 / 20 : ℝ) * (248 / 9) * (25 / 14) ≤ 603 / 5 := by norm_num

theorem simultaneous_length_arithmetic {H U D : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hD : 0 ≤ D) (hquantile : U ≤ (25 / 14 : ℝ) * D) :
    (2 + (49 / 20 : ℝ) * (18 + (248 / 9 : ℝ) * (H - 3 / 2))) * U ≤
      (603 / 5 : ℝ) * H * D := by
  have hmul := mul_le_mul_of_nonneg_left hquantile
    (show 0 ≤ (49 / 20 : ℝ) * (248 / 9) * H by positivity)
  have hHD := mul_nonneg hH hD
  nlinarith

theorem weighted_coefficient_rational :
    (16 : ℝ) * (12 / 19) + 8 * (1025 / 1024) ≤ 3623 / 200 := by norm_num

theorem objective_length_arithmetic {H : ℝ} (hH : 0 ≤ H) :
    2 + (45 / 16 : ℝ) * (18 + (3623 / 200 : ℝ) * (H - 3 / 2)) ≤
      (1019 / 20 : ℝ) * H := by nlinarith

theorem center_log_bound (N h H : ℕ) (hN : 0 < N) (hh : 0 < h)
    (hcard : (N : ℝ) ≤ (7 / 10 : ℝ) * h)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H) :
    Real.log (N : ℝ) / Real.log 2 ≤ (H : ℝ) - 3 / 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hNsq : 2 * (N : ℝ) ^ 2 ≤ (h : ℝ) ^ 2 := by
    have h := mul_self_le_mul_self hNR.le hcard
    nlinarith
  have hlogN := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (N : ℝ) ^ 2) hNsq
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlogN
  have hlogh := Real.log_le_log (by positivity : (0 : ℝ) < 2 * h) hpower
  rw [Real.log_mul (by norm_num) hhR.ne', Real.log_pow] at hlogh
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  norm_num at hlogN
  nlinarith

end BuyAtBulkTight.Rounding
