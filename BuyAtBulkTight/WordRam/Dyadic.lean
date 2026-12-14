import BuyAtBulkTight.WordRam.SignificantBits
import Mathlib.Algebra.Order.Field.Power

/-!
# Short dyadics and upward rounding of a quotient

A dyadic is stored as a natural mantissa and a signed binary exponent.
The quotient rounder uses bit lengths and one exact comparison to locate
its binary interval; the only ceiling is applied to the normalized rational.
The integer-input prefix rounder will call it only on short mantissas.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

structure Dyadic where
  mantissa : ℕ
  exponent : ℤ
deriving DecidableEq, Repr

namespace Dyadic

def value (d : Dyadic) : ℚ := (d.mantissa : ℚ) * (2 : ℚ) ^ d.exponent

def zero : Dyadic := ⟨0, 0⟩

def shift (d : Dyadic) (e : ℤ) : Dyadic := ⟨d.mantissa, d.exponent + e⟩

@[simp] theorem value_zero : zero.value = 0 := by simp [zero, value]

theorem value_nonneg (d : Dyadic) : 0 ≤ d.value := by
  unfold value
  positivity

theorem value_pos (d : Dyadic) (positive : 0 < d.mantissa) : 0 < d.value := by
  unfold value
  positivity

theorem shift_value (d : Dyadic) (e : ℤ) :
    (d.shift e).value = d.value * (2 : ℚ) ^ e := by
  simp only [shift, value, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

/-- Normalize the single carry produced by an upward `precision`-bit rounding. -/
def normalize (precision m : ℕ) (e : ℤ) : Dyadic :=
  if m = 2 ^ precision then ⟨2 ^ (precision - 1), e + 1⟩ else ⟨m, e⟩

theorem normalize_value (precision m : ℕ) (e : ℤ) (hp : 0 < precision) :
    (normalize precision m e).value = (m : ℚ) * (2 : ℚ) ^ e := by
  unfold normalize
  split_ifs with carry
  · subst m
    have powers : (2 : ℚ) ^ (precision - 1) * 2 = (2 : ℚ) ^ precision := by
      rw [← pow_succ]
      congr 1
      omega
    simp only [value, Nat.cast_pow, Nat.cast_ofNat,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    calc
      _ = ((2 : ℚ) ^ (precision - 1) * 2) * (2 : ℚ) ^ e := by ring
      _ = _ := by rw [powers]
  · rfl

theorem normalize_mantissa_bits (precision m : ℕ) (e : ℤ)
    (hp : 0 < precision) (bounded : m ≤ 2 ^ precision) :
    (normalize precision m e).mantissa.size ≤ precision := by
  apply Nat.size_le.mpr
  unfold normalize
  split_ifs with carry
  · dsimp only
    exact Nat.pow_lt_pow_right (by decide) (by omega : precision - 1 < precision)
  · dsimp only
    omega

theorem normalize_mantissa_pos (precision m : ℕ) (e : ℤ) (positive : 0 < m) :
    0 < (normalize precision m e).mantissa := by
  unfold normalize
  split_ifs
  · exact Nat.two_pow_pos _
  · exact positive

theorem normalize_exponent_bound (precision m : ℕ) (e : ℤ) :
    (normalize precision m e).exponent.natAbs ≤ e.natAbs + 1 := by
  unfold normalize
  split_ifs
  · exact Int.natAbs_add_le e 1
  · exact Nat.le_add_right _ _

end Dyadic

def binaryExponent (n d : ℕ) : ℤ := (n.size - 1 : ℕ) - (d.size - 1 : ℕ)

def binaryScale (n d : ℕ) : ℚ := (2 : ℚ) ^ binaryExponent n d

theorem binaryScale_eq (n d : ℕ) :
    binaryScale n d = (2 : ℚ) ^ (n.size - 1) / (2 : ℚ) ^ (d.size - 1) := by
  simp only [binaryScale, binaryExponent,
    zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

theorem leading_power_bounds (n : ℕ) (hn : 0 < n) :
    (2 : ℚ) ^ (n.size - 1) ≤ n ∧ (n : ℚ) < 2 * (2 : ℚ) ^ (n.size - 1) := by
  have sizePos := Nat.size_pos.mpr hn
  have lower : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  have upper := Nat.lt_size_self n
  have powers : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [powers] at upper
  exact ⟨by exact_mod_cast lower, by exact_mod_cast upper⟩

theorem binaryScale_bounds (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    binaryScale n d / 2 < (n : ℚ) / d ∧
      (n : ℚ) / d < 2 * binaryScale n d := by
  have bn := leading_power_bounds n hn
  have bd := leading_power_bounds d hd
  have dn : (0 : ℚ) < d := by exact_mod_cast hd
  have pn : (0 : ℚ) < (2 : ℚ) ^ (n.size - 1) := by positivity
  have pd : (0 : ℚ) < (2 : ℚ) ^ (d.size - 1) := by positivity
  rw [binaryScale_eq]
  constructor
  · rw [div_div]
    apply (div_lt_div_iff₀ (mul_pos pd (by norm_num)) dn).mpr
    nlinarith
  · rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ dn pd).mpr
    nlinarith

/-- One comparison corrects the difference of numerator/denominator bit lengths. -/
def quotientExponent (n d : ℕ) : ℤ :=
  if (n : ℚ) / d < binaryScale n d then binaryExponent n d - 1 else binaryExponent n d

theorem quotientExponent_bounds (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (2 : ℚ) ^ quotientExponent n d ≤ (n : ℚ) / d ∧
      (n : ℚ) / d < 2 * (2 : ℚ) ^ quotientExponent n d := by
  have bounds := binaryScale_bounds n d hn hd
  unfold quotientExponent
  split_ifs with below
  · have scale : (2 : ℚ) ^ (binaryExponent n d - 1) = binaryScale n d / 2 := by
      simp only [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, binaryScale]
    rw [scale]
    constructor
    · exact bounds.1.le
    · convert below using 1
      ring
  · exact ⟨le_of_not_gt below, bounds.2⟩

def quantumExponent (precision n d : ℕ) : ℤ :=
  quotientExponent n d - (precision - 1 : ℕ)

def quantum (precision n d : ℕ) : ℚ := (2 : ℚ) ^ quantumExponent precision n d

theorem quantum_pos (precision n d : ℕ) : 0 < quantum precision n d := by
  unfold quantum
  positivity

theorem quantum_eq (precision n d : ℕ) :
    quantum precision n d = (2 : ℚ) ^ quotientExponent n d / (2 : ℚ) ^ (precision - 1) := by
  simp only [quantum, quantumExponent,
    zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

theorem quotient_scaled_bounds (precision n d : ℕ) (hp : 0 < precision)
    (hn : 0 < n) (hd : 0 < d) :
    (2 : ℚ) ^ (precision - 1) ≤ ((n : ℚ) / d) / quantum precision n d ∧
      ((n : ℚ) / d) / quantum precision n d < (2 : ℚ) ^ precision := by
  have bounds := quotientExponent_bounds n d hn hd
  have positive := quantum_pos precision n d
  have ppos : (0 : ℚ) < (2 : ℚ) ^ (precision - 1) := by positivity
  have low : (2 : ℚ) ^ (precision - 1) * quantum precision n d =
      (2 : ℚ) ^ quotientExponent n d := by
    rw [quantum_eq]
    field_simp
  have high : (2 : ℚ) ^ precision * quantum precision n d =
      2 * (2 : ℚ) ^ quotientExponent n d := by
    have powers : (2 : ℚ) ^ precision = 2 * (2 : ℚ) ^ (precision - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [powers, mul_assoc, low]
  constructor
  · apply (le_div_iff₀ positive).mpr
    rw [low]
    exact bounds.1
  · apply (div_lt_iff₀ positive).mpr
    rw [high]
    exact bounds.2

def quotientMantissa (precision n d : ℕ) : ℕ :=
  ⌈((n : ℚ) / d) / quantum precision n d⌉₊

def roundQuotient (precision n d : ℕ) : Dyadic :=
  Dyadic.normalize precision (quotientMantissa precision n d) (quantumExponent precision n d)

theorem quotientMantissa_bounds (precision n d : ℕ) (hp : 0 < precision)
    (hn : 0 < n) (hd : 0 < d) :
    0 < quotientMantissa precision n d ∧ quotientMantissa precision n d ≤ 2 ^ precision := by
  have bounds := quotient_scaled_bounds precision n d hp hn hd
  constructor
  · apply Nat.ceil_pos.mpr
    exact (by positivity : (0 : ℚ) < (2 : ℚ) ^ (precision - 1)).trans_le bounds.1
  · apply Nat.ceil_le.mpr
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using bounds.2.le

theorem roundQuotient_bits (precision n d : ℕ) (hp : 0 < precision)
    (hn : 0 < n) (hd : 0 < d) :
    (roundQuotient precision n d).mantissa.size ≤ precision :=
  Dyadic.normalize_mantissa_bits _ _ _ hp (quotientMantissa_bounds precision n d hp hn hd).2

theorem roundQuotient_pos (precision n d : ℕ) (hp : 0 < precision)
    (hn : 0 < n) (hd : 0 < d) :
    0 < (roundQuotient precision n d).mantissa :=
  Dyadic.normalize_mantissa_pos _ _ _ (quotientMantissa_bounds precision n d hp hn hd).1

theorem ceil_quantum_bounds (q step scale : ℚ) (hq : 0 ≤ q)
    (hs : 0 < step) (hp : 0 < scale) (large : scale ≤ q / step) :
    q ≤ (⌈q / step⌉₊ : ℚ) * step ∧
      (⌈q / step⌉₊ : ℚ) * step ≤ (1 + 1 / scale) * q := by
  have lower := (div_le_iff₀ hs).mp (Nat.le_ceil (q / step))
  have upper := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg hq hs.le)).le hs.le
  rw [add_mul, one_mul, div_mul_cancel₀ _ hs.ne'] at upper
  have stepBound : step ≤ q / scale := by
    apply (le_div_iff₀ hp).mpr
    simpa only [mul_comm] using (le_div_iff₀ hs).mp large
  refine ⟨lower, ?_⟩
  calc
    _ ≤ q + step := upper
    _ ≤ q + q / scale := add_le_add le_rfl stepBound
    _ = _ := by ring

theorem roundQuotient_bounds (precision n d : ℕ) (hp : 0 < precision)
    (hn : 0 < n) (hd : 0 < d) :
    (n : ℚ) / d ≤ (roundQuotient precision n d).value ∧
      (roundQuotient precision n d).value ≤ roundingFactor precision * ((n : ℚ) / d) := by
  rw [roundQuotient, Dyadic.normalize_value _ _ _ hp]
  exact ceil_quantum_bounds ((n : ℚ) / d) (quantum precision n d)
    ((2 : ℚ) ^ (precision - 1)) (by positivity) (quantum_pos precision n d)
    (by positivity) (quotient_scaled_bounds precision n d hp hn hd).1

end BuyAtBulkTight.WordRam
