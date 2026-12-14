import BuyAtBulkTight.Rounding.Height
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Exact parameters and arithmetic used by the combinatorial LP solver. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Numerics
open BuyAtBulkTight.Rounding

def reciprocalSteps (epsilon : ℝ) : ℕ := ⌈4 / epsilon⌉₊

def stepSize (epsilon : ℝ) : ℝ := 1 / reciprocalSteps epsilon

def iterations (r h k : ℕ) : ℕ := r * roundingHeight h * k^2

theorem reciprocalSteps_pos {epsilon : ℝ} (heps : 0 < epsilon) :
    0 < reciprocalSteps epsilon := by
  exact Nat.ceil_pos.mpr (div_pos (by norm_num) heps)

theorem stepSize_pos {epsilon : ℝ} (heps : 0 < epsilon) :
    0 < stepSize epsilon := by
  unfold stepSize
  exact div_pos (by norm_num) (by exact_mod_cast reciprocalSteps_pos heps)

theorem stepSize_le {epsilon : ℝ} (heps : 0 < epsilon) :
    stepSize epsilon ≤ epsilon / 4 := by
  have hk : (0:ℝ) < reciprocalSteps epsilon := by
    exact_mod_cast reciprocalSteps_pos heps
  have hc := Nat.le_ceil (4 / epsilon)
  have hm : 4 ≤ (reciprocalSteps epsilon : ℝ) * epsilon :=
    (div_le_iff₀ heps).mp hc
  apply (div_le_iff₀ hk).mpr
  nlinarith

theorem reciprocalSteps_bound {epsilon : ℝ} (heps : 0 < epsilon)
    (heps1 : epsilon ≤ 1) : (reciprocalSteps epsilon : ℝ) < 5 / epsilon := by
  have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 4 / epsilon by positivity)
  change (reciprocalSteps epsilon : ℝ) < 4 / epsilon + 1 at hc
  apply hc.trans_le
  apply (le_div_iff₀ heps).mpr
  have he := div_mul_cancel₀ (4:ℝ) heps.ne'
  nlinarith

theorem log_requests_le_height (h : ℕ) (hh : 0 < h) :
    Real.log h ≤ (roundingHeight h : ℝ) := by
  have hpos : (0:ℝ) < h := by exact_mod_cast hh
  have hp : (h:ℝ) ≤ (2:ℝ)^roundingHeight h :=
    (by linarith : (h:ℝ) ≤ 2*h).trans (roundingHeight_power h)
  have hl := Real.log_le_log hpos hp
  rw [Real.log_pow] at hl
  have htwo : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  exact hl.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (roundingHeight h) :
    (0:ℝ) ≤ roundingHeight h) (sub_nonneg.mpr htwo)])

theorem iterations_pos (r h k : ℕ) (hr : 0 < r) (hh : 0 < h) (hk : 0 < k) :
    0 < iterations r h k := by
  unfold iterations
  exact Nat.mul_pos (Nat.mul_pos hr (roundingHeight_pos h hh)) (pow_pos hk _)

theorem iteration_identity (r h k : ℕ) (hk : 0 < k) :
    (1 / (k:ℝ))^2 * (iterations r h k : ℝ) = r * roundingHeight h := by
  have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  unfold iterations
  push_cast
  field_simp

theorem iterations_suffice (r h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    (r:ℝ) * Real.log h ≤ (1/(k:ℝ))^2 * (iterations r h k : ℝ) := by
  rw [iteration_identity r h k hk]
  exact mul_le_mul_of_nonneg_left (log_requests_le_height h hh) (Nat.cast_nonneg _)

theorem reciprocal_power_ge_two (k : ℕ) (hk : 0 < k) :
    (2:ℝ) ≤ (1+1/(k:ℝ))^k := by
  have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(k:ℝ) by
    linarith [one_div_nonneg.mpr (Nat.cast_nonneg k : (0:ℝ)≤k)]) k
  have he : (k:ℝ)*(1/(k:ℝ)) = 1 := by field_simp
  rw [he] at hb
  norm_num at hb ⊢
  exact hb

theorem last_geometric_guess (h k : ℕ) (hk : 0 < k) :
    (h:ℝ) ≤ (1+1/(k:ℝ))^(k * roundingHeight h) := by
  have hp : (h:ℝ) ≤ (2:ℝ)^roundingHeight h :=
    (by nlinarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)] : (h:ℝ) ≤ 2*h).trans
      (roundingHeight_power h)
  rw [pow_mul]
  apply hp.trans
  gcongr
  exact reciprocal_power_ge_two k hk

theorem last_guess_bounds_benchmark {L F : ℝ} (h k : ℕ)
    (hL : 0 ≤ L) (hF : F ≤ h * L) (hk : 0 < k) :
    F ≤ L * (1+1/(k:ℝ))^(k * roundingHeight h) := by
  have hg := mul_le_mul_of_nonneg_left (last_geometric_guess h k hk) hL
  nlinarith

theorem cubic_accuracy {epsilon eta : ℝ} (heps1 : epsilon ≤ 1)
    (heta : 0 ≤ eta) (hetale : eta ≤ epsilon/4) :
    (1+eta)^3 ≤ 1+epsilon := by
  have hquarter : eta ≤ 1/4 := by linarith
  have hsquare : eta^2 ≤ eta/4 := by
    nlinarith [mul_nonneg heta (sub_nonneg.mpr hquarter)]
  have hcube : eta^3 ≤ eta/16 := by
    nlinarith [mul_nonneg (sq_nonneg eta) (sub_nonneg.mpr hquarter)]
  nlinarith

theorem chosen_step_accuracy {epsilon : ℝ} (heps : 0 < epsilon)
    (heps1 : epsilon ≤ 1) : (1+stepSize epsilon)^3 ≤ 1+epsilon :=
  cubic_accuracy heps1 (stepSize_pos heps).le (stepSize_le heps)

theorem rounding_slack : (342/5:ℝ) * (1+1/250) < 69 := by norm_num

#print axioms iterations_suffice
#print axioms last_geometric_guess
#print axioms chosen_step_accuracy

end BuyAtBulkTight.Solver.Numerics
