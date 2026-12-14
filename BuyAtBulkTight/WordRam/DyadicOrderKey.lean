import BuyAtBulkTight.WordRam.InputEncoding

/-! Exact bounded integer keys for short dyadic coefficients.
Only the mantissa is shifted, by at most its fixed precision.  The possibly
large signed exponent contributes to an integer rank.  The key preserves
the exact rational order, including equality and zero, without expanding
the dyadic value into a huge numerator or denominator. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

namespace Dyadic

def normalizedMantissa (precision : ℕ) (d : Dyadic) : ℕ :=
  d.mantissa * 2 ^ (precision - d.mantissa.size)

def leadingExponent (d : Dyadic) : ℤ := d.exponent + d.mantissa.size

theorem normalizedMantissa_bounds (precision : ℕ) (d : Dyadic)
    (positive : 0 < d.mantissa) (bits : d.mantissa.size ≤ precision) :
    2 ^ (precision - 1) ≤ d.normalizedMantissa precision ∧
      d.normalizedMantissa precision < 2 ^ precision := by
  have sizePositive := Nat.size_pos.mpr positive
  have lower : 2 ^ (d.mantissa.size - 1) ≤ d.mantissa := Nat.lt_size.mp (by omega)
  have upper := Nat.lt_size_self d.mantissa
  constructor
  · have product := Nat.mul_le_mul_right (2 ^ (precision - d.mantissa.size)) lower
    rw [← pow_add, show d.mantissa.size - 1 + (precision - d.mantissa.size) = precision - 1 by omega] at product
    exact product
  · have product := Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos (precision - d.mantissa.size))
    rw [← pow_add, Nat.add_sub_of_le bits] at product
    exact product

theorem normalizedMantissa_value (precision : ℕ) (d : Dyadic)
    (bits : d.mantissa.size ≤ precision) :
    d.value = (d.normalizedMantissa precision : ℚ) * (2 : ℚ) ^ (d.leadingExponent - (precision : ℤ)) := by
  have exponent : ((precision - d.mantissa.size : ℕ) : ℤ) +
      (d.exponent + (d.mantissa.size : ℤ) - (precision : ℤ)) = d.exponent := by omega
  unfold value normalizedMantissa leadingExponent
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), exponent]

theorem leadingExponent_bounds (d : Dyadic) (positive : 0 < d.mantissa) :
    (2 : ℚ) ^ (d.leadingExponent - 1) ≤ d.value ∧ d.value < (2 : ℚ) ^ d.leadingExponent := by
  have sizePositive := Nat.size_pos.mpr positive
  have lower := (leading_power_bounds d.mantissa positive).1
  have upper : (d.mantissa : ℚ) < (2 : ℚ) ^ d.mantissa.size := by
    exact_mod_cast Nat.lt_size_self d.mantissa
  have split (n : ℕ) : (2 : ℚ) ^ (d.exponent + (n : ℤ)) =
      (2 : ℚ) ^ n * (2 : ℚ) ^ d.exponent := by
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, mul_comm]
  have first : d.leadingExponent - 1 = d.exponent + ((d.mantissa.size - 1 : ℕ) : ℤ) := by
    unfold leadingExponent
    omega
  constructor
  · rw [first, split]
    exact mul_le_mul_of_nonneg_right lower (le_of_lt (zpow_pos (by norm_num : (0 : ℚ) < 2) _))
  · rw [leadingExponent, split]
    exact mul_lt_mul_of_pos_right upper (zpow_pos (by norm_num : (0 : ℚ) < 2) _)

theorem value_lt_of_leadingExponent_lt (first second : Dyadic)
    (firstPositive : 0 < first.mantissa) (secondPositive : 0 < second.mantissa)
    (order : first.leadingExponent < second.leadingExponent) : first.value < second.value := by
  have gap : first.leadingExponent ≤ second.leadingExponent - 1 := by omega
  exact (first.leadingExponent_bounds firstPositive).2.trans_le
    ((zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) gap).trans
      (second.leadingExponent_bounds secondPositive).1)

theorem value_lt_iff_normalized (precision : ℕ) (first second : Dyadic)
    (firstPositive : 0 < first.mantissa) (secondPositive : 0 < second.mantissa)
    (firstBits : first.mantissa.size ≤ precision) (secondBits : second.mantissa.size ≤ precision) :
    first.value < second.value ↔ first.leadingExponent < second.leadingExponent ∨
      (first.leadingExponent = second.leadingExponent ∧
        first.normalizedMantissa precision < second.normalizedMantissa precision) := by
  have equalRank (equal : first.leadingExponent = second.leadingExponent) :
      first.value < second.value ↔ first.normalizedMantissa precision < second.normalizedMantissa precision := by
    rw [first.normalizedMantissa_value precision firstBits,
      second.normalizedMantissa_value precision secondBits, equal,
      mul_lt_mul_iff_left₀ (zpow_pos (by norm_num : (0 : ℚ) < 2) _), Nat.cast_lt]
  constructor
  · intro order
    by_cases before : first.leadingExponent < second.leadingExponent
    · exact Or.inl before
    have equal : first.leadingExponent = second.leadingExponent := by
      by_contra different
      have reverse : second.leadingExponent < first.leadingExponent := by omega
      exact (not_lt_of_ge (value_lt_of_leadingExponent_lt second first secondPositive firstPositive reverse).le) order
    exact Or.inr ⟨equal, (equalRank equal).mp order⟩
  · rintro (before | ⟨equal, digits⟩)
    · exact value_lt_of_leadingExponent_lt first second firstPositive secondPositive before
    · exact (equalRank equal).mpr digits

def orderRank (bias : ℕ) (d : Dyadic) : ℕ := (d.exponent + (bias : ℤ)).toNat + d.mantissa.size

def orderKey (precision bias : ℕ) (d : Dyadic) : ℕ :=
  if d.mantissa = 0 then 0 else d.orderRank bias * 2 ^ precision + d.normalizedMantissa precision

theorem exponent_bias_nonneg (bias : ℕ) (d : Dyadic) (bounded : d.exponent.natAbs ≤ bias) :
    0 ≤ d.exponent + (bias : ℤ) := by
  have negative : -d.exponent ≤ ((-d.exponent).natAbs : ℤ) := Int.le_natAbs
  simp only [Int.natAbs_neg] at negative
  omega

theorem orderRank_cast (bias : ℕ) (d : Dyadic) (bounded : d.exponent.natAbs ≤ bias) :
    (d.orderRank bias : ℤ) = d.leadingExponent + bias := by
  unfold orderRank leadingExponent
  rw [Nat.cast_add, Int.toNat_of_nonneg (d.exponent_bias_nonneg bias bounded)]
  omega

theorem orderRank_le (precision bias : ℕ) (d : Dyadic)
    (bounded : d.exponent.natAbs ≤ bias) (bits : d.mantissa.size ≤ precision) :
    d.orderRank bias ≤ 2 * bias + precision := by
  have cast := d.orderRank_cast bias bounded
  have upper : d.exponent ≤ (d.exponent.natAbs : ℤ) := Int.le_natAbs
  unfold leadingExponent at cast
  omega

theorem orderKey_pos (precision bias : ℕ) (d : Dyadic) (positive : 0 < d.mantissa) :
    0 < d.orderKey precision bias := by
  have rankPositive : 0 < d.orderRank bias := by
    have bits := Nat.size_pos.mpr positive
    unfold orderRank
    omega
  have product := Nat.mul_pos rankPositive (Nat.two_pow_pos precision)
  simp only [orderKey, Nat.ne_of_gt positive, ite_false]
  omega

theorem orderKey_zero_iff (precision bias : ℕ) (d : Dyadic) :
    d.orderKey precision bias = 0 ↔ d.mantissa = 0 := by
  by_cases zero : d.mantissa = 0
  · simp [orderKey, zero]
  · have positive := d.orderKey_pos precision bias (Nat.pos_of_ne_zero zero)
    omega

private theorem rank_digit_lt_iff (base firstRank secondRank firstDigit secondDigit : ℕ)
    (firstBound : firstDigit < base) (secondBound : secondDigit < base) :
    firstRank * base + firstDigit < secondRank * base + secondDigit ↔
      firstRank < secondRank ∨ (firstRank = secondRank ∧ firstDigit < secondDigit) := by
  have step (a b : ℕ) (order : a < b) : a * base + base ≤ b * base := by
    have scaled := Nat.mul_le_mul_right base order
    simpa only [Nat.succ_mul] using scaled
  constructor
  · intro order
    by_cases before : firstRank < secondRank
    · exact Or.inl before
    have equal : firstRank = secondRank := by
      by_contra different
      have opposite := step secondRank firstRank (by omega)
      omega
    exact Or.inr ⟨equal, by subst secondRank; omega⟩
  · rintro (before | ⟨rfl, digits⟩)
    · have scaled := step firstRank secondRank before
      omega
    · omega

theorem orderKey_lt_iff (precision bias : ℕ) (first second : Dyadic)
    (firstExponent : first.exponent.natAbs ≤ bias) (secondExponent : second.exponent.natAbs ≤ bias)
    (firstBits : first.mantissa.size ≤ precision) (secondBits : second.mantissa.size ≤ precision) :
    first.orderKey precision bias < second.orderKey precision bias ↔ first.value < second.value := by
  by_cases firstZero : first.mantissa = 0
  · have zeroKey : first.orderKey precision bias = 0 := (first.orderKey_zero_iff precision bias).mpr firstZero
    have zeroValue : first.value = 0 := by simp [value, firstZero]
    rw [zeroKey, zeroValue]
    by_cases secondZero : second.mantissa = 0
    · simp [orderKey, value, secondZero]
    · exact iff_of_true (second.orderKey_pos precision bias (Nat.pos_of_ne_zero secondZero))
        (second.value_pos (Nat.pos_of_ne_zero secondZero))
  by_cases secondZero : second.mantissa = 0
  · have zeroKey : second.orderKey precision bias = 0 := (second.orderKey_zero_iff precision bias).mpr secondZero
    have zeroValue : second.value = 0 := by simp [value, secondZero]
    rw [zeroKey, zeroValue]
    simp only [Nat.not_lt_zero, not_lt_of_ge first.value_nonneg]
  have firstPositive := Nat.pos_of_ne_zero firstZero
  have secondPositive := Nat.pos_of_ne_zero secondZero
  have firstBounds := first.normalizedMantissa_bounds precision firstPositive firstBits
  have secondBounds := second.normalizedMantissa_bounds precision secondPositive secondBits
  have firstRank := first.orderRank_cast bias firstExponent
  have secondRank := second.orderRank_cast bias secondExponent
  have rankOrder : first.orderRank bias < second.orderRank bias ↔
      first.leadingExponent < second.leadingExponent := by omega
  have rankEqual : first.orderRank bias = second.orderRank bias ↔
      first.leadingExponent = second.leadingExponent := by omega
  rw [orderKey, ite_eq_right firstZero, orderKey, ite_eq_right secondZero,
    rank_digit_lt_iff _ _ _ _ _ firstBounds.2 secondBounds.2,
    value_lt_iff_normalized precision first second firstPositive secondPositive firstBits secondBits,
    rankOrder, rankEqual]

theorem orderKey_le_iff (precision bias : ℕ) (first second : Dyadic)
    (firstExponent : first.exponent.natAbs ≤ bias) (secondExponent : second.exponent.natAbs ≤ bias)
    (firstBits : first.mantissa.size ≤ precision) (secondBits : second.mantissa.size ≤ precision) :
    first.orderKey precision bias ≤ second.orderKey precision bias ↔ first.value ≤ second.value := by
  rw [← not_lt, ← not_lt,
    orderKey_lt_iff precision bias second first secondExponent firstExponent secondBits firstBits]

theorem orderKey_eq_iff (precision bias : ℕ) (first second : Dyadic)
    (firstExponent : first.exponent.natAbs ≤ bias) (secondExponent : second.exponent.natAbs ≤ bias)
    (firstBits : first.mantissa.size ≤ precision) (secondBits : second.mantissa.size ≤ precision) :
    first.orderKey precision bias = second.orderKey precision bias ↔ first.value = second.value := by
  rw [le_antisymm_iff, le_antisymm_iff,
    orderKey_le_iff precision bias first second firstExponent secondExponent firstBits secondBits,
    orderKey_le_iff precision bias second first secondExponent firstExponent secondBits firstBits]

theorem orderKey_lt (precision bias : ℕ) (d : Dyadic)
    (bounded : d.exponent.natAbs ≤ bias) (bits : d.mantissa.size ≤ precision) :
    d.orderKey precision bias < (2 * bias + precision + 1) * 2 ^ precision := by
  by_cases zero : d.mantissa = 0
  · rw [(d.orderKey_zero_iff precision bias).mpr zero]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos precision)
  · have digits := (d.normalizedMantissa_bounds precision (Nat.pos_of_ne_zero zero) bits).2
    have rank := d.orderRank_le precision bias bounded bits
    rw [orderKey, ite_eq_right zero]
    calc
      _ < d.orderRank bias * 2 ^ precision + 2 ^ precision := Nat.add_lt_add_left digits _
      _ = (d.orderRank bias + 1) * 2 ^ precision := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Dyadic

/-- Both an eighteen-bit rounded coefficient and a product of two such
coefficients have exponent magnitude at most this bias for total input L. -/
def paperKeyBias (inputBits : ℕ) : ℕ := 2 * inputBits + 114

theorem paperKeyBudget_lt (inputBits problemSize : ℕ) :
    (2 * paperKeyBias inputBits + 37) * 2 ^ 36 < 2 ^ (wordLength inputBits problemSize + 44) := by
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + problemSize)
  change 2 + inputBits + problemSize ≤ 2 ^ wordLength inputBits problemSize at words
  have rank : 2 * paperKeyBias inputBits + 37 < 2 ^ (wordLength inputBits problemSize + 8) := by
    rw [pow_add]
    norm_num
    unfold paperKeyBias
    omega
  have product := Nat.mul_lt_mul_of_pos_right rank (Nat.two_pow_pos 36)
  rw [← pow_add] at product
  convert product using 1

theorem paperOrderKey_lt (inputBits problemSize : ℕ) (d : Dyadic)
    (bounded : d.exponent.natAbs ≤ paperKeyBias inputBits) (bits : d.mantissa.size ≤ 36) :
    d.orderKey 36 (paperKeyBias inputBits) < 2 ^ (wordLength inputBits problemSize + 44) :=
  (d.orderKey_lt 36 (paperKeyBias inputBits) bounded bits).trans (paperKeyBudget_lt inputBits problemSize)

#print axioms Dyadic.orderKey_lt_iff
#print axioms Dyadic.orderKey_eq_iff
#print axioms paperOrderKey_lt

end BuyAtBulkTight.WordRam
