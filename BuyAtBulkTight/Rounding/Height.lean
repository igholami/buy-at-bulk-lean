import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace BuyAtBulkTight.Rounding

/-- Exactly the paper's ceiling of log₂(2h), represented as an integer. -/
def roundingHeight (h : ℕ) : ℕ := Nat.clog 2 (2*h)

theorem roundingHeight_eq_ceil (h : ℕ) :
    roundingHeight h = ⌈Real.log (2*h) / Real.log 2⌉₊ := by
  rw [roundingHeight, ← Real.natCeil_logb_natCast]
  simp only [Real.logb, Nat.cast_mul, Nat.cast_ofNat]

theorem roundingHeight_pos (h : ℕ) (hh : 0 < h) : 0 < roundingHeight h :=
  Nat.clog_pos (by norm_num) (by omega)

theorem roundingHeight_power (h : ℕ) :
    (2*h : ℝ) ≤ (2:ℝ)^roundingHeight h := by
  have hn := Nat.le_pow_clog (by norm_num : 1 < (2:ℕ)) (2*h)
  exact_mod_cast hn

theorem roundingHeight_ge_three (h : ℕ) (hh : 3 ≤ h) : 3 ≤ roundingHeight h := by
  have hn : (2:ℕ) < Nat.clog 2 (2*h) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < (2:ℕ))).mpr (by norm_num; omega)
  exact hn

def roundingLevels (h : ℕ) : ℕ := (roundingHeight h - 1)/2

theorem roundingLevels_pos (h : ℕ) (hh : 3 ≤ h) : 0 < roundingLevels h := by
  have := roundingHeight_ge_three h hh
  unfold roundingLevels
  omega

theorem roundingLevels_bounds (h : ℕ) (hh : 0 < h) :
    2*roundingLevels h+1 ≤ roundingHeight h ∧ roundingHeight h ≤ 2*roundingLevels h+2 := by
  have := roundingHeight_pos h hh
  unfold roundingLevels
  omega

end BuyAtBulkTight.Rounding
