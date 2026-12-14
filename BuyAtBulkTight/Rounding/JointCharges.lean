import BuyAtBulkTight.Rounding.BuyingLevels
import BuyAtBulkTight.Covering.LogarithmicTail

/-!
# Charging capped center prices and covering excess together

The middle-range estimate uses a finite scale induction.  It proves
`log y ≤ 3 (J - s(y))`, which is sufficient for exactly the manuscript's
joint bound and avoids an appeal to interpolation between grid points.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Covering
open scoped BigOperators

def cappedSum (J : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, min 1 ((4 : ℝ) ^ j / y)

theorem cappedSum_nonneg (J : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ cappedSum J y := by
  apply Finset.sum_nonneg
  intro j _
  exact le_min (by norm_num) (div_nonneg (by positivity) hy)

theorem cappedSum_le_levels (J : ℕ) (y : ℝ) : cappedSum J y ≤ J := by
  calc
    cappedSum J y ≤ ∑ _j ∈ Finset.range J, (1 : ℝ) :=
      Finset.sum_le_sum (fun _ _ => min_le_left _ _)
    _ = J := by simp

theorem cappedSum_scale (J : ℕ) {y : ℝ} (hy : y ≠ 0) :
    cappedSum (J + 1) y = min 1 (1 / y) + cappedSum J (y / 4) := by
  unfold cappedSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [pow_succ]
  field_simp

theorem log_four_bounds : (4 / 3 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ (139 / 100 : ℝ) := by
  have heq : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 1
    norm_num
  rw [heq]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem small_log_deficit {y : ℝ} (hy : 1 ≤ y) (hy4 : y ≤ 4) :
    Real.log y ≤ 3 * (1 - 1 / y) := by
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hinv : (1 / y) * y = (1 : ℝ) := by field_simp
  by_cases hy3 : y ≤ 3
  · have hlog := Real.log_le_sub_one_of_pos hypos
    have hprod : 0 ≤ (3 - y) * (y - 1) := mul_nonneg (sub_nonneg.mpr hy3) (sub_nonneg.mpr hy)
    have hdef : y - 1 ≤ 3 * (1 - 1 / y) := by
      apply (mul_le_mul_iff_left₀ hypos).mp
      nlinarith
    exact hlog.trans hdef
  · have hlog := (Real.log_le_log hypos hy4).trans log_four_bounds.2
    have hinvbound : 1 / y ≤ (1 / 3 : ℝ) := by
      apply (div_le_div_iff₀ hypos (by norm_num : (0 : ℝ) < 3)).mpr
      linarith
    linarith

/-- The loss in capped center contributions pays for every logarithmic
cover charge in the middle range. -/
theorem log_le_capped_deficit (J : ℕ) {y : ℝ} (hy : 1 ≤ y) (hyJ : y ≤ (4 : ℝ) ^ J) :
    Real.log y ≤ 3 * ((J : ℝ) - cappedSum J y) := by
  induction J generalizing y with
  | zero =>
    have heq : y = 1 := le_antisymm (by simpa using hyJ) hy
    simp [heq, cappedSum]
  | succ J ih =>
    have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy
    rw [cappedSum_scale J hypos.ne']
    push_cast
    by_cases hy4 : y ≤ 4
    · have hlog := small_log_deficit hy hy4
      have hsum := cappedSum_le_levels J (y / 4)
      have hterm := min_le_right (1 : ℝ) (1 / y)
      linarith
    · have hy4pos : 4 < y := lt_of_not_ge hy4
      have hscaled : 1 ≤ y / 4 := by linarith
      have hscaledtop : y / 4 ≤ (4 : ℝ) ^ J := by
        rw [pow_succ] at hyJ
        linarith
      have hinner := ih hscaled hscaledtop
      have hlog : Real.log y = Real.log (y / 4) + Real.log 4 := by
        rw [Real.log_div hypos.ne' (by norm_num)]
        ring
      have hsmall : 1 / y ≤ (1 / 4 : ℝ) := by
        apply (div_le_div_iff₀ hypos (by norm_num : (0 : ℝ) < 4)).mpr
        linarith
      have hterm := min_le_right (1 : ℝ) (1 / y)
      rw [hlog]
      linarith [log_four_bounds.2]

theorem geometric_four_sum (J : ℕ) :
    3 * (∑ j ∈ Finset.range J, (4 : ℝ) ^ j) = (4 : ℝ) ^ J - 1 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem cappedSum_large_le (J : ℕ) {y : ℝ} (hy : 0 < y) (hyJ : (4 : ℝ) ^ J ≤ y) :
    cappedSum J y ≤ 1 / 3 := by
  have hsum : cappedSum J y ≤ (∑ j ∈ Finset.range J, (4 : ℝ) ^ j) / y := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun j _ => min_le_right _ _)
  apply hsum.trans
  apply (div_le_iff₀ hy).mpr
  have hgeom := geometric_four_sum J
  linarith

/-- The joint coefficient of a positive resource price. -/
theorem joint_charge_bound (J H : ℕ) {A y : ℝ}
    (hA : (147 / 2 : ℝ) ≤ A) (hy : 0 < y)
    (hJH : 2 * J + 1 ≤ H) (hH : 3 ≤ H) :
    A * cappedSum J y + 21 * min (1 + (7 / 8 : ℝ) * H) (logPlus (4 * y)) ≤
      (A / 2) * ((H : ℝ) - 1) + 21 * Real.log 4 := by
  have hAnonneg : 0 ≤ A := by linarith
  have hJHR : 2 * (J : ℝ) + 1 ≤ H := by exact_mod_cast hJH
  have hHR : (3 : ℝ) ≤ H := by exact_mod_cast hH
  have hAJ : A * J ≤ (A / 2) * ((H : ℝ) - 1) := by
    nlinarith [mul_nonneg hAnonneg (show 0 ≤ (H : ℝ) - 1 - 2 * J by linarith)]
  by_cases hy1 : y ≤ 1
  · have hsum := mul_le_mul_of_nonneg_left (cappedSum_le_levels J y) hAnonneg
    have hlog : logPlus (4 * y) ≤ Real.log 4 := by
      apply max_le (by linarith [log_four_bounds.1])
      exact Real.log_le_log (by positivity) (by linarith)
    have hterm := (min_le_right (1 + (7 / 8 : ℝ) * H) (logPlus (4 * y))).trans hlog
    linarith
  · have hyge : 1 ≤ y := le_of_lt (lt_of_not_ge hy1)
    have hlogy : 0 ≤ Real.log y := Real.log_nonneg hyge
    have hlog4y : logPlus (4 * y) = Real.log 4 + Real.log y := by
      rw [logPlus, max_eq_right (Real.log_nonneg (by linarith))]
      exact Real.log_mul (by norm_num) hy.ne'
    by_cases hyJ : y ≤ (4 : ℝ) ^ J
    · have hdef := log_le_capped_deficit J hyge hyJ
      have hdefnonneg : 0 ≤ (J : ℝ) - cappedSum J y := sub_nonneg.mpr (cappedSum_le_levels J y)
      have hpay := mul_nonneg (show 0 ≤ A - 63 by linarith) hdefnonneg
      have hterm := min_le_right (1 + (7 / 8 : ℝ) * H) (logPlus (4 * y))
      rw [hlog4y] at hterm
      rw [hlog4y]
      nlinarith
    · have hsum := mul_le_mul_of_nonneg_left (cappedSum_large_le J hy (le_of_lt (lt_of_not_ge hyJ))) hAnonneg
      have hterm := min_le_left (1 + (7 / 8 : ℝ) * H) (logPlus (4 * y))
      have hprod : 0 ≤ (A - 147 / 2) * ((H : ℝ) - 3) :=
        mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hHR)
      nlinarith [log_four_bounds.1]

theorem baseline_absorbed {A : ℝ} (hA : (147 / 2 : ℝ) ≤ A) :
    8 + 21 * Real.log 4 ≤ (A + 1) / 2 := by
  linarith [log_four_bounds.2]

end BuyAtBulkTight.Rounding
