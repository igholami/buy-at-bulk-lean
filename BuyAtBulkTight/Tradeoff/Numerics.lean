import BuyAtBulkTight.Tradeoff.Parameters
import BuyAtBulkTight.Tradeoff.Specification

set_option autoImplicit false

/-! Absolute constants in the tradeoff after quantile retention. -/

noncomputable section
namespace BuyAtBulkTight.Tradeoff
open BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner.TreeFamily

theorem buying_factor_ge_seven (g : ℝ) (hg : 2 ≤ g) : 7 ≤ 1 + 2 * g ^ 3 := by
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hg 3
  norm_num at hp
  linarith

theorem joint_coefficient_bound (g : ℝ) (hg : 1 ≤ g) :
    (21 * (1 + 2 * g ^ 3) / 2 + 1) / 2 ≤ (65 / 4 : ℝ) * g ^ 3 := by
  have hp : 1 ≤ g ^ 3 := one_le_pow₀ hg
  nlinarith

theorem retained_buying_bound (H : ℕ) (g B : ℝ) (hg : 1 ≤ g) (hB : 0 ≤ B) :
    ((21 * (1 + 2 * g ^ 3) / 2 + 1) / 2) * H * B / (11 / 25 : ℝ) ≤
      (1625 / 44 : ℝ) * ((H : ℝ) * g ^ 3) * B := by
  have hm := mul_le_mul_of_nonneg_right (joint_coefficient_bound g hg)
    (show (0 : ℝ) ≤ (H : ℝ) * B by positivity)
  have hs := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 25 / 11 by norm_num)
  convert hs using 1 <;> ring

theorem buying_tradeoff_bound (h t : ℕ) (hh : 0 < h) (ht : 0 < t)
    (B : ℝ) (hB : 0 ≤ B) :
    ((21 * (1 + 2 * radius (roundingHeight h) t ^ 3) / 2 + 1) / 2) *
        roundingHeight h * B / (11 / 25 : ℝ) ≤
      4800 * t * (h : ℝ) ^ (1 / (t : ℝ)) * B := by
  have hg : 1 ≤ radius (roundingHeight h) t := (one_lt_radius _ _).le
  have ha := retained_buying_bound (roundingHeight h) (radius (roundingHeight h) t) B hg hB
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (height_radius_tradeoff h t hh ht)
      (show (0 : ℝ) ≤ 1625 / 44 by norm_num)) hB
  apply ha.trans (hb.trans _)
  have hn : 0 ≤ (t : ℝ) * (h : ℝ) ^ (1 / (t : ℝ)) * B :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hB
  nlinarith

theorem retained_length_bound (t : ℕ) (ht : 0 < t) (q U D : ℝ)
    (hq : q ≤ 6 * t) (hU : 0 ≤ U) (hD : 0 ≤ D) (hquantile : U ≤ (25 / 14 : ℝ) * D) :
    (2 + 6 * (22 + 40 * q)) * U ≤ 3000 * t * D := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hcoeff : 2 + 6 * (22 + 40 * q) ≤ 1574 * t := by linarith
  have hm1 := mul_le_mul_of_nonneg_right hcoeff hU
  have hm2 := mul_le_mul_of_nonneg_left hquantile (show (0 : ℝ) ≤ 1574 * t by positivity)
  have hm3 : (1574 * (t : ℝ)) * ((25 / 14 : ℝ) * D) ≤ 3000 * t * D := by
    nlinarith [mul_nonneg (Nat.cast_nonneg t) hD]
  exact hm1.trans (hm2.trans hm3)

theorem direct_length_bound (t : ℕ) (ht : 0 < t) (D : ℝ) (hD : 0 ≤ D) :
    2 * D ≤ 3000 * t * D := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  exact mul_le_mul_of_nonneg_right (by linarith) hD

theorem direct_buying_bound (h t : ℕ) (hh : 0 < h) (ht : 0 < t) (B : ℝ) (hB : 0 ≤ B) :
    4 * B ≤ 4800 * t * (h : ℝ) ^ (1 / (t : ℝ)) * B := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp := request_power_ge_one h t hh
  have hm := mul_le_mul htR hp (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ t)
  exact mul_le_mul_of_nonneg_right (by nlinarith) hB

end BuyAtBulkTight.Tradeoff
