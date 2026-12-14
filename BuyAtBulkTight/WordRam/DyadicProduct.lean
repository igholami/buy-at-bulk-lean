import BuyAtBulkTight.WordRam.InputEncoding

/-! Exact products of short dyadic inputs, without rounding a second time. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam.Dyadic

def product (first second : Dyadic) : Dyadic :=
  ⟨first.mantissa * second.mantissa, first.exponent + second.exponent⟩

theorem product_value (first second : Dyadic) :
    (first.product second).value = first.value * second.value := by
  simp only [product, value, Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

theorem product_bits (first second : Dyadic)
    (firstBits : first.mantissa.size ≤ 18) (secondBits : second.mantissa.size ≤ 18) :
    (first.product second).mantissa.size ≤ 36 := by
  have firstBound := Nat.size_le.mp firstBits
  have secondBound := Nat.size_le.mp secondBits
  apply Nat.size_le.mpr
  have product := Nat.mul_lt_mul_of_lt_of_lt firstBound secondBound
  simpa only [Dyadic.product, ← pow_add] using product

theorem product_exponent_le (first second : Dyadic) (firstBound secondBound : ℕ)
    (firstExponent : first.exponent.natAbs ≤ firstBound)
    (secondExponent : second.exponent.natAbs ≤ secondBound) :
    (first.product second).exponent.natAbs ≤ firstBound + secondBound :=
  (Int.natAbs_add_le first.exponent second.exponent).trans
    (Nat.add_le_add firstExponent secondExponent)

end BuyAtBulkTight.WordRam.Dyadic
