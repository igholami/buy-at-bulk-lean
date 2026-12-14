import BuyAtBulkTight.Marginal.Oracle
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false

/-! The exact iteration count and an explicit polynomial bound on its size. -/
namespace BuyAtBulkTight.Marginal
noncomputable section

def logarithmicRounds (m : ℕ) : ℕ :=
  Nat.ceil (Real.log (2*(m : ℝ)) / Real.log 2)

def duration (c m : ℕ) : ℕ := c^2*(c+1)*m*logarithmicRounds m

theorem log_le_rounds (m : ℕ) (hm : 0 < m) :
    Real.log (m : ℝ) ≤ logarithmicRounds m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlognon := Real.log_nonneg hmone
  have hlogtwo : Real.log 2 ≤ (1 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left hlogtwo hlognon
  have hmono := Real.log_le_log hmpos (by linarith : (m : ℝ) ≤ 2*m)
  have hdiv : Real.log (m : ℝ) ≤ Real.log (2*(m : ℝ))/Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    nlinarith
  exact hdiv.trans (Nat.le_ceil _)

theorem logarithmicRounds_pos (m : ℕ) (hm : 0 < m) : 0 < logarithmicRounds m := by
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < Real.log (2*(m : ℝ))/Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  exact Nat.one_le_ceil_iff.mpr hlog

theorem duration_pos (c m : ℕ) (hc : 0 < c) (hm : 0 < m) : 0 < duration c m := by
  unfold duration
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hc _) (Nat.succ_pos _)) hm)
    (logarithmicRounds_pos m hm)

theorem duration_cast (c m : ℕ) :
    (duration c m : ℝ) = (c : ℝ)^2*((c : ℝ)+1)*(m : ℝ)*(logarithmicRounds m : ℝ) := by
  simp [duration]

theorem duration_budget (c m : ℕ) (hc : 0 < c) (hm : 0 < m)
    (K : ℝ) (hK : 0 < K) :
    ((c : ℝ)*(((c : ℝ)+1)*(m : ℝ)*K)*Real.log (m : ℝ))/(duration c m : ℝ) ≤ K/(c : ℝ) := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hT : (0 : ℝ) < duration c m := by exact_mod_cast duration_pos c m hc hm
  apply (div_le_iff₀ hT).mpr
  calc
    _ ≤ ((c : ℝ)*(((c : ℝ)+1)*(m : ℝ)*K))*(logarithmicRounds m : ℝ) :=
      mul_le_mul_of_nonneg_left (log_le_rounds m hm) (by positivity)
    _ = (K/(c : ℝ))*(duration c m : ℝ) := by
      rw [duration_cast]
      field_simp

theorem logarithmicRounds_le_four_mul (m : ℕ) (hm : 0 < m) :
    logarithmicRounds m ≤ 4*m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have half : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have upper := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2*m)
  unfold logarithmicRounds
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_left half (by positivity : (0 : ℝ) ≤ 4*m)
  nlinarith

theorem duration_polynomial_size (c m : ℕ) (hm : 0 < m) :
    duration c m ≤ 4*c^2*(c+1)*m^2 := by
  unfold duration
  calc
    _ ≤ (c^2*(c+1)*m)*(4*m) := Nat.mul_le_mul_left _ (logarithmicRounds_le_four_mul m hm)
    _ = _ := by ring

end
end BuyAtBulkTight.Marginal
