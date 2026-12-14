import BuyAtBulkTight.Rounding.Height
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Integer choice of the tradeoff radius

The exponent is the ceiling of `H/(6t)`, written with natural-number
division. The estimates below use this actual bounded integer choice.
-/

noncomputable section
namespace BuyAtBulkTight.Tradeoff
open BuyAtBulkTight.Rounding

def steps (H t : ℕ) : ℕ := (H - 1) / (6 * t) + 1

def radius (H t : ℕ) : ℝ := (2 : ℝ) ^ steps H t

theorem steps_pos (H t : ℕ) : 0 < steps H t := by
  exact Nat.succ_pos _

theorem steps_le_height (H t : ℕ) (hH : 0 < H) : steps H t ≤ H := by
  have := Nat.div_le_self (H - 1) (6 * t)
  unfold steps
  omega

theorem height_le_six_mul_steps (H t : ℕ) (hH : 0 < H) (ht : 0 < t) :
    H ≤ 6 * t * steps H t := by
  have hm := Nat.mod_lt (H - 1) (show 0 < 6 * t by omega)
  have hd := Nat.mod_add_div (H - 1) (6 * t)
  simp only [steps, Nat.mul_add, Nat.mul_one]
  omega

theorem steps_le_real (H t : ℕ) (ht : 0 < t) :
    (steps H t : ℝ) ≤ (H : ℝ) / (6 * t) + 1 := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hd := (Nat.div_mul_le_self (H - 1) (6 * t)).trans (Nat.sub_le H 1)
  have hdR : (((H - 1) / (6 * t) : ℕ) : ℝ) * (6 * t) ≤ (H : ℝ) := by
    exact_mod_cast hd
  have hq := (le_div_iff₀ (show (0 : ℝ) < 6 * t by positivity)).mpr hdR
  simpa only [steps, Nat.cast_add, Nat.cast_one] using add_le_add hq (le_refl (1 : ℝ))

theorem radius_ge_two (H t : ℕ) : 2 ≤ radius H t := by
  simpa only [radius, pow_one] using
    (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (steps_pos H t))

theorem radius_pos (H t : ℕ) : 0 < radius H t := lt_of_lt_of_le (by norm_num) (radius_ge_two H t)

theorem one_lt_radius (H t : ℕ) : 1 < radius H t := lt_of_lt_of_le (by norm_num) (radius_ge_two H t)

theorem log_radius (H t : ℕ) : Real.log (radius H t) = steps H t * Real.log 2 := by
  exact Real.log_pow 2 (steps H t)

theorem logarithmic_radius_bound (H t : ℕ) (hH : 0 < H) (ht : 0 < t)
    (N : ℝ) (hlog : Real.log N / Real.log 2 ≤ H) :
    Real.log N / Real.log (radius H t) ≤ 6 * t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogg : 0 < Real.log (radius H t) := Real.log_pos (one_lt_radius H t)
  have hs : (H : ℝ) ≤ 6 * t * steps H t := by
    exact_mod_cast height_le_six_mul_steps H t hH ht
  have hn := (div_le_iff₀ hlog2).mp hlog
  have hscale := mul_le_mul_of_nonneg_right hs hlog2.le
  apply (div_le_iff₀ hlogg).mpr
  rw [log_radius]
  nlinarith

theorem roundingHeight_power_lt_four (h : ℕ) (hh : 0 < h) :
    (2 : ℝ) ^ roundingHeight h < 4 * h := by
  have hH := roundingHeight_pos h hh
  have hp : (2 : ℕ) ^ (roundingHeight h - 1) < 2 * h := by
    simpa only [roundingHeight, Nat.pred_eq_sub_one] using
      (Nat.pow_pred_clog_lt_self (by norm_num : 1 < (2 : ℕ)) (show 1 < 2 * h by omega))
  have he : roundingHeight h = (roundingHeight h - 1) + 1 := by omega
  have hn : (2 : ℕ) ^ roundingHeight h < 4 * h := by
    rw [he, pow_succ]
    omega
  exact_mod_cast hn

theorem radius_cube_bound (H t : ℕ) (ht : 0 < t) :
    radius H t ^ 3 ≤ 8 * (2 : ℝ) ^ ((H : ℝ) / (2 * t)) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hs := steps_le_real H t ht
  have he : 3 * ((H : ℝ) / (6 * t)) = (H : ℝ) / (2 * t) := by
    field_simp
    <;> ring
  have hstep : (steps H t : ℝ) * 3 ≤ 3 + (H : ℝ) / (2 * t) := by linarith
  calc
    radius H t ^ 3 = (2 : ℝ) ^ ((steps H t : ℝ) * 3) := by
      simpa only [radius, Real.rpow_natCast, Nat.cast_ofNat] using
        (Real.rpow_mul_natCast (x := (2 : ℝ)) (by norm_num) (steps H t : ℝ) 3).symm
    _ ≤ (2 : ℝ) ^ (3 + (H : ℝ) / (2 * t)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep
    _ = 8 * (2 : ℝ) ^ ((H : ℝ) / (2 * t)) := by
      rw [Real.rpow_add (by norm_num)]
      norm_num

theorem height_le_half_power (H t : ℕ) (ht : 0 < t) :
    (H : ℝ) ≤ 4 * t * ((2 : ℝ) ^ ((H : ℝ) / (2 * t)) - 1) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hx : 0 < (2 : ℝ) ^ ((H : ℝ) / (2 * t)) := Real.rpow_pos_of_pos (by norm_num) _
  have hl := Real.log_le_sub_one_of_pos hx
  rw [Real.log_rpow (by norm_num)] at hl
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlower := mul_le_mul_of_nonneg_left hlog2
    (show (0 : ℝ) ≤ (H : ℝ) / (2 * t) by positivity)
  have hm := mul_le_mul_of_nonneg_left (hlower.trans hl) (show (0 : ℝ) ≤ 4 * t by positivity)
  have he : 4 * (t : ℝ) * ((H : ℝ) / (2 * t) * (1 / 2)) = H := by
    field_simp
    <;> ring
  rwa [he] at hm

theorem height_radius_cube_bound (H t : ℕ) (ht : 0 < t) :
    (H : ℝ) * radius H t ^ 3 ≤ 32 * t * (2 : ℝ) ^ ((H : ℝ) / t) := by
  let x := (2 : ℝ) ^ ((H : ℝ) / (2 * t))
  have hx : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
  have hg := radius_cube_bound H t ht
  have hH := height_le_half_power H t ht
  change radius H t ^ 3 ≤ 8 * x at hg
  change (H : ℝ) ≤ 4 * t * (x - 1) at hH
  have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have he : x ^ 2 = (2 : ℝ) ^ ((H : ℝ) / t) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  calc
    (H : ℝ) * radius H t ^ 3 ≤ H * (8 * x) := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg H)
    _ ≤ (4 * t * (x - 1)) * (8 * x) := mul_le_mul_of_nonneg_right hH (by positivity)
    _ ≤ 32 * t * x ^ 2 := by nlinarith [mul_nonneg htR hx]
    _ = _ := by rw [he]

theorem height_power_tradeoff (h t : ℕ) (hh : 0 < h) (ht : 0 < t) :
    (2 : ℝ) ^ ((roundingHeight h : ℝ) / t) ≤ 4 * (h : ℝ) ^ (1 / (t : ℝ)) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hexp : (1 : ℝ) / t ≤ 1 := (div_le_one htR).mpr ht1
  have hp := (roundingHeight_power_lt_four h hh).le
  calc
    (2 : ℝ) ^ ((roundingHeight h : ℝ) / t) =
        ((2 : ℝ) ^ roundingHeight h) ^ (1 / (t : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    _ ≤ (4 * (h : ℝ)) ^ (1 / (t : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hp (by positivity)
    _ = (4 : ℝ) ^ (1 / (t : ℝ)) * (h : ℝ) ^ (1 / (t : ℝ)) :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg h)
    _ ≤ 4 * (h : ℝ) ^ (1 / (t : ℝ)) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hexp) (Real.rpow_nonneg (Nat.cast_nonneg h) _)

theorem height_radius_tradeoff (h t : ℕ) (hh : 0 < h) (ht : 0 < t) :
    (roundingHeight h : ℝ) * radius (roundingHeight h) t ^ 3 ≤
      128 * t * (h : ℝ) ^ (1 / (t : ℝ)) := by
  have hm := mul_le_mul_of_nonneg_left (height_power_tradeoff h t hh ht)
    (show (0 : ℝ) ≤ 32 * t by positivity)
  exact (height_radius_cube_bound (roundingHeight h) t ht).trans (hm.trans_eq (by ring))

/-- The actual radius is polynomially bounded even when `t` is large. -/
theorem radius_lt_four_requests (h t : ℕ) (hh : 0 < h) :
    radius (roundingHeight h) t < 4 * h := by
  have hs := steps_le_height (roundingHeight h) t (roundingHeight_pos h hh)
  have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hs
  exact hp.trans_lt (roundingHeight_power_lt_four h hh)

/-- Natural division selects an exponent within the finite search range. -/
theorem steps_spec (H t : ℕ) (hH : 0 < H) (ht : 0 < t) :
    1 ≤ steps H t ∧ steps H t ≤ H ∧ H ≤ 6 * t * steps H t :=
  ⟨steps_pos H t, steps_le_height H t hH, height_le_six_mul_steps H t hH ht⟩

theorem steps_minimal (H t k : ℕ) (hH : 0 < H) (ht : 0 < t)
    (hk : H ≤ 6 * t * k) : steps H t ≤ k := by
  have hlt : H - 1 < k * (6 * t) := by
    rw [Nat.mul_comm k]
    omega
  have hd : (H - 1) / (6 * t) < k :=
    (Nat.div_lt_iff_lt_mul (show 0 < 6 * t by omega)).mpr hlt
  exact hd

/-- The bounded integer formula is exactly the stated ceiling. -/
theorem steps_eq_ceil (H t : ℕ) (hH : 0 < H) (ht : 0 < t) :
    steps H t = ⌈(H : ℝ) / (6 * t)⌉₊ := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  apply le_antisymm
  · apply steps_minimal H t _ hH ht
    have hc := Nat.le_ceil ((H : ℝ) / (6 * t))
    have hm := (div_le_iff₀ (show (0 : ℝ) < 6 * t by positivity)).mp hc
    have hm' : (H : ℝ) ≤ 6 * t * (⌈(H : ℝ) / (6 * t)⌉₊ : ℝ) := by nlinarith
    exact_mod_cast hm'
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (show (0 : ℝ) < 6 * t by positivity)).mpr
    have hm : (H : ℝ) ≤ 6 * t * steps H t := by
      exact_mod_cast height_le_six_mul_steps H t hH ht
    nlinarith

theorem request_power_ge_one (h t : ℕ) (hh : 0 < h) :
    1 ≤ (h : ℝ) ^ (1 / (t : ℝ)) := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  simpa only [Real.rpow_zero] using
    (Real.rpow_le_rpow_of_exponent_le hhR (show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity))

end BuyAtBulkTight.Tradeoff
