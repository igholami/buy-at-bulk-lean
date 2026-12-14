import BuyAtBulkTight.WordRam.DyadicOrderKey

/-! Recover the exact largest power of two below a positive dyadic value
from its bounded order key.  Only the signed exponent is constructed. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def keyScaleExponent (bias key : ℕ) : ℤ := (key / 2 ^ 36 : ℕ) - (bias : ℤ) - 1

def keyScale (bias key : ℕ) : Dyadic :=
  if key = 0 then Dyadic.zero else ⟨1, keyScaleExponent bias key⟩

namespace Dyadic

theorem orderKey_div (bias : ℕ) (d : Dyadic)
    (positive : 0 < d.mantissa) (bits : d.mantissa.size ≤ 36) :
    d.orderKey 36 bias / 2 ^ 36 = d.orderRank bias := by
  have digits := (d.normalizedMantissa_bounds 36 positive bits).2
  simp only [orderKey, Nat.ne_of_gt positive, ite_false]
  omega

theorem orderKey_mod (bias : ℕ) (d : Dyadic)
    (positive : 0 < d.mantissa) (bits : d.mantissa.size ≤ 36) :
    d.orderKey 36 bias % 2 ^ 36 = d.normalizedMantissa 36 := by
  have digits := (d.normalizedMantissa_bounds 36 positive bits).2
  simp only [orderKey, Nat.ne_of_gt positive, ite_false]
  omega

theorem keyScaleExponent_eq (bias : ℕ) (d : Dyadic)
    (positive : 0 < d.mantissa) (bits : d.mantissa.size ≤ 36)
    (bounded : d.exponent.natAbs ≤ bias) :
    keyScaleExponent bias (d.orderKey 36 bias) = d.leadingExponent - 1 := by
  rw [keyScaleExponent, d.orderKey_div bias positive bits, d.orderRank_cast bias bounded]
  omega

theorem keyScale_value (bias : ℕ) (d : Dyadic)
    (positive : 0 < d.mantissa) (bits : d.mantissa.size ≤ 36)
    (bounded : d.exponent.natAbs ≤ bias) :
    (keyScale bias (d.orderKey 36 bias)).value = (2 : ℚ) ^ (d.leadingExponent - 1) := by
  have nonzero := Nat.ne_of_gt (d.orderKey_pos 36 bias positive)
  simp only [keyScale, nonzero, ite_false, value, Nat.cast_one, one_mul,
    d.keyScaleExponent_eq bias positive bits bounded]

theorem keyScale_bounds (bias : ℕ) (d : Dyadic)
    (positive : 0 < d.mantissa) (bits : d.mantissa.size ≤ 36)
    (bounded : d.exponent.natAbs ≤ bias) :
    0 < (keyScale bias (d.orderKey 36 bias)).value ∧
      (keyScale bias (d.orderKey 36 bias)).value ≤ d.value ∧
      d.value < 2 * (keyScale bias (d.orderKey 36 bias)).value := by
  rw [d.keyScale_value bias positive bits bounded]
  have bounds := d.leadingExponent_bounds positive
  refine ⟨zpow_pos (by norm_num) _, bounds.1, ?_⟩
  have step : 2 * (2 : ℚ) ^ (d.leadingExponent - 1) = (2 : ℚ) ^ d.leadingExponent := by
    calc
      _ = (2 : ℚ) ^ (d.leadingExponent - 1) * (2 : ℚ) ^ (1 : ℤ) := by rw [zpow_one, mul_comm]
      _ = (2 : ℚ) ^ ((d.leadingExponent - 1) + 1) :=
        (zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0) _ _).symm
      _ = _ := by congr 1; omega
  rw [step]
  exact bounds.2

theorem keyScale_largest_power (bias : ℕ) (d : Dyadic)
    (positive : 0 < d.mantissa) (bits : d.mantissa.size ≤ 36)
    (bounded : d.exponent.natAbs ≤ bias) (exponent : ℤ)
    (below : (2 : ℚ) ^ exponent ≤ d.value) :
    (2 : ℚ) ^ exponent ≤ (keyScale bias (d.orderKey 36 bias)).value := by
  rw [d.keyScale_value bias positive bits bounded]
  apply zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
  have upper := (d.leadingExponent_bounds positive).2
  by_contra failure
  have reverse : d.leadingExponent ≤ exponent := by omega
  have comparison := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) reverse
  exact (not_lt_of_ge (comparison.trans below)) upper

theorem keyScale_zero_iff (bias : ℕ) (d : Dyadic) :
    (keyScale bias (d.orderKey 36 bias)).value = 0 ↔ d.value = 0 := by
  by_cases zero : d.mantissa = 0
  · simp [keyScale, orderKey, zero, value, Dyadic.zero]
  · have positive := Nat.pos_of_ne_zero zero
    have keyPositive := d.orderKey_pos 36 bias positive
    have scalePositive : 0 < (keyScale bias (d.orderKey 36 bias)).value := by
      simp only [keyScale, Nat.ne_of_gt keyPositive, ite_false, value, Nat.cast_one, one_mul]
      exact zpow_pos (by norm_num) _
    exact iff_of_false (ne_of_gt scalePositive) (ne_of_gt (d.value_pos positive))

end Dyadic

def keyScaleExponentCode (bias key : ℕ) : ℕ :=
  let rank := key / 2 ^ 36
  if rank ≤ bias then 2 * (bias + 1 - rank) + 1 else 2 * (rank - bias - 1)

theorem keyScaleExponentCode_eq (bias key : ℕ) :
    keyScaleExponentCode bias key = signedCode (keyScaleExponent bias key) := by
  unfold keyScaleExponentCode keyScaleExponent signedCode
  by_cases below : key / 2 ^ 36 ≤ bias
  · have negative : ((key / 2 ^ 36 : ℕ) : ℤ) - (bias : ℤ) - 1 < 0 := by omega
    have magnitude := Int.ofNat_natAbs_of_nonpos negative.le
    rw [ite_eq_left below, ite_eq_left negative]
    omega
  · have nonnegative : 0 ≤ ((key / 2 ^ 36 : ℕ) : ℤ) - (bias : ℤ) - 1 := by omega
    have magnitude := Int.natAbs_of_nonneg nonnegative
    rw [ite_eq_right below, ite_eq_right (not_lt_of_ge nonnegative)]
    omega

def keyScaleCode (bias key : ℕ) : ℕ :=
  if key = 0 then 0 else 1 + 2 ^ 18 * keyScaleExponentCode bias key

theorem keyScaleCode_eq (bias key : ℕ) :
    keyScaleCode bias key = (keyScale bias key).encode18 := by
  simp only [keyScaleCode, keyScale, Dyadic.encode18]
  split_ifs <;> simp [Dyadic.zero, signedCode, keyScaleExponentCode_eq]

theorem keyScaleCode_decode (bias key : ℕ) :
    Dyadic.decode18 (keyScaleCode bias key) = keyScale bias key := by
  rw [keyScaleCode_eq]
  apply Dyadic.decode18_encode18
  unfold keyScale
  split_ifs <;> norm_num [Dyadic.zero]

theorem keyScaleExponentCode_le (bias key : ℕ)
    (keyBound : key < (2 * bias + 37) * 2 ^ 36) :
    keyScaleExponentCode bias key ≤ 2 * bias + 72 := by
  unfold keyScaleExponentCode
  dsimp only
  split_ifs <;> omega

theorem keyScaleCode_lt (bias key w : ℕ)
    (keyBound : key < (2 * bias + 37) * 2 ^ 36)
    (budget : (2 * bias + 37) * 2 ^ 36 < 2 ^ w) :
    keyScaleCode bias key < 2 ^ w := by
  have exponent := keyScaleExponentCode_le bias key keyBound
  unfold keyScaleCode
  split_ifs <;> omega

#print axioms Dyadic.keyScale_bounds
#print axioms Dyadic.keyScale_largest_power
#print axioms keyScaleCode_decode

end BuyAtBulkTight.WordRam
