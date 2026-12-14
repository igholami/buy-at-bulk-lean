import BuyAtBulkTight.WordRam.BinaryInputScan

/-!
# The short quotient using bounded integer operations

The third rounding step needs only eighteen-bit numerator/denominator
mantissas.  Shifting the numerator by the fixed constant 36 gives enough
integer bits to determine its binary interval.  Two remainder tests then
round the quotient upward exactly.  The result is proved equal to the
earlier significant-bit quotient, not just approximately equivalent.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def quotientScaled (n : ℕ) : ℕ := n * 2 ^ 36
def quotientFloor (n d : ℕ) : ℕ := quotientScaled n / d
def quotientDiscard (n d : ℕ) : ℕ := (quotientFloor n d).size - 18
def wordMantissa (n d : ℕ) : ℕ :=
  quotientFloor n d / 2 ^ quotientDiscard n d +
    if quotientFloor n d % 2 ^ quotientDiscard n d + quotientScaled n % d = 0 then 0 else 1
def wordExponent (n d : ℕ) : ℤ := (quotientDiscard n d : ℤ) - 36
def wordQuotient (n d : ℕ) : Dyadic := Dyadic.normalize 18 (wordMantissa n d) (wordExponent n d)

theorem quotientFloor_large (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (denominatorBits : d < 2 ^ 18) : 2 ^ 18 ≤ quotientFloor n d := by
  apply (Nat.le_div_iff_mul_le denominator).mpr
  unfold quotientScaled
  norm_num at denominatorBits ⊢
  nlinarith

theorem quotientFloor_size (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (numeratorBits : n ≤ 2 ^ 18) (denominatorBits : d < 2 ^ 18) :
    18 < (quotientFloor n d).size ∧ (quotientFloor n d).size ≤ 55 := by
  refine ⟨Nat.lt_size.mpr (quotientFloor_large n d positive denominator denominatorBits), ?_⟩
  apply Nat.size_le.mpr
  have floorBound := Nat.div_le_self (quotientScaled n) d
  change quotientFloor n d ≤ quotientScaled n at floorBound
  unfold quotientScaled at floorBound
  norm_num at numeratorBits floorBound ⊢
  nlinarith

theorem quotientDiscard_bounds (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (numeratorBits : n ≤ 2 ^ 18) (denominatorBits : d < 2 ^ 18) :
    0 < quotientDiscard n d ∧ quotientDiscard n d ≤ 37 := by
  have bounds := quotientFloor_size n d positive denominator numeratorBits denominatorBits
  unfold quotientDiscard
  omega

theorem ceil_ratio_divmod (A B : ℕ) (positive : 0 < B) :
    ⌈((A : ℚ) / B)⌉₊ = A / B + if A % B = 0 then 0 else 1 := by
  have decomposition := Nat.div_add_mod A B
  have remainder := Nat.mod_lt A positive
  have hB : (0 : ℚ) < B := by exact_mod_cast positive
  have decomposition' : ((A / B : ℕ) : ℚ) * B + (A % B : ℕ) = A := by
    exact_mod_cast (show (A / B) * B + A % B = A by simpa only [Nat.mul_comm] using decomposition)
  by_cases zero : A % B = 0
  · have equal : (A : ℚ) / B = (A / B : ℕ) := by
      apply (div_eq_iff hB.ne').mpr
      simpa only [zero, Nat.cast_zero, add_zero] using decomposition'.symm
    simp [zero, equal]
  · have remainderPositive : (0 : ℚ) < (A % B : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    have remainderSmall : ((A % B : ℕ) : ℚ) < B := by exact_mod_cast remainder
    have lower : ((A / B : ℕ) : ℚ) < (A : ℚ) / B := by
      apply (lt_div_iff₀ hB).mpr
      linarith
    have upper : (A : ℚ) / B ≤ ((A / B + 1 : ℕ) : ℚ) := by
      apply (div_le_iff₀ hB).mpr
      push_cast
      nlinarith
    simp only [ite_eq_right zero]
    exact le_antisymm (Nat.ceil_le.mpr upper) (Nat.succ_le_iff.mpr (Nat.lt_ceil.mpr lower))

theorem wordMantissa_ceil (n d : ℕ) (denominator : 0 < d) :
    wordMantissa n d = ⌈((quotientScaled n : ℚ) / (d * 2 ^ quotientDiscard n d : ℕ))⌉₊ := by
  rw [ceil_ratio_divmod _ _ (Nat.mul_pos denominator (Nat.two_pow_pos _)),
    ← Nat.div_div_eq_div_mul, Nat.mod_mul]
  unfold wordMantissa quotientFloor
  have nonzero := denominator.ne'
  simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, nonzero, false_or, and_comm]

private theorem binary_interval_unique (q : ℚ) (e f : ℤ)
    (first : (2 : ℚ) ^ e ≤ q ∧ q < (2 : ℚ) ^ (e + 1))
    (second : (2 : ℚ) ^ f ≤ q ∧ q < (2 : ℚ) ^ (f + 1)) : e = f := by
  apply le_antisymm
  · by_contra bad
    have powers := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show f + 1 ≤ e by omega)
    exact (not_lt_of_ge (powers.trans first.1)) second.2
  · by_contra bad
    have powers := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show e + 1 ≤ f by omega)
    exact (not_lt_of_ge (powers.trans second.1)) first.2

theorem quotientFloor_exponent (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (denominatorBits : d < 2 ^ 18) :
    quotientExponent n d = (((quotientFloor n d).size - 1 : ℕ) : ℤ) - 36 := by
  let V := quotientFloor n d
  have large := quotientFloor_large n d positive denominator denominatorBits
  have vpos : 0 < V := lt_of_lt_of_le (by norm_num) large
  have sizePositive : 0 < V.size := Nat.size_pos.mpr vpos
  have lower := (leading_power_bounds V vpos).1
  have upper : V + 1 ≤ 2 ^ V.size := Nat.lt_size_self V
  have divide := Nat.div_add_mod (quotientScaled n) d
  have remainder := Nat.mod_lt (quotientScaled n) denominator
  have hD : (0 : ℚ) < d := by exact_mod_cast denominator
  have lowFloor : (V : ℚ) ≤ (n : ℚ) / d * 2 ^ 36 := by
    have natural : V * d ≤ quotientScaled n := by
      exact Nat.div_mul_le_self (quotientScaled n) d
    have bound : (V : ℚ) * d ≤ (n : ℚ) * 2 ^ 36 := by exact_mod_cast natural
    have divided := (le_div_iff₀ hD).mpr bound
    convert divided using 1 <;> ring
  have highFloor : (n : ℚ) / d * 2 ^ 36 < V + 1 := by
    have natural : quotientScaled n < (V + 1) * d := by
      dsimp [V, quotientFloor] at *
      nlinarith
    have bound : (n : ℚ) * 2 ^ 36 < ((V : ℚ) + 1) * d := by exact_mod_cast natural
    have identity : (n : ℚ) / d * 2 ^ 36 * d = (n : ℚ) * 2 ^ 36 := by field_simp
    nlinarith
  let e : ℤ := ((V.size - 1 : ℕ) : ℤ) - 36
  have scale : (2 : ℚ) ^ e = (2 : ℚ) ^ (V.size - 1) / 2 ^ 36 := by
    simp only [e, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    norm_num
  have nextScale : (2 : ℚ) ^ (e + 1) = (2 : ℚ) ^ V.size / 2 ^ 36 := by
    have exponent : e + 1 = (V.size : ℤ) - 36 := by dsimp [e]; omega
    rw [exponent, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    norm_num
  have exponentBounds := quotientExponent_bounds n d positive denominator
  apply binary_interval_unique ((n : ℚ) / d)
  · refine ⟨exponentBounds.1, ?_⟩
    simpa only [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, mul_comm] using exponentBounds.2
  · rw [scale, nextScale]
    constructor
    · exact (div_le_iff₀ (by norm_num : (0 : ℚ) < 2 ^ 36)).mpr (lower.trans lowFloor)
    · apply (lt_div_iff₀ (by norm_num : (0 : ℚ) < 2 ^ 36)).mpr
      exact highFloor.trans_le (by exact_mod_cast upper)

theorem wordExponent_eq (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (denominatorBits : d < 2 ^ 18) : wordExponent n d = quantumExponent 18 n d := by
  have large := Nat.lt_size.mpr (quotientFloor_large n d positive denominator denominatorBits)
  rw [quantumExponent, quotientFloor_exponent n d positive denominator denominatorBits]
  unfold wordExponent quotientDiscard
  norm_num
  omega

theorem wordMantissa_eq (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (denominatorBits : d < 2 ^ 18) : wordMantissa n d = quotientMantissa 18 n d := by
  rw [wordMantissa_ceil n d denominator]
  unfold quotientMantissa quantum
  rw [← wordExponent_eq n d positive denominator denominatorBits]
  congr 1
  simp only [wordExponent, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast,
    quotientScaled, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  norm_num
  ring

theorem wordQuotient_eq (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (denominatorBits : d < 2 ^ 18) : wordQuotient n d = roundQuotient 18 n d := by
  unfold wordQuotient roundQuotient
  rw [wordMantissa_eq n d positive denominator denominatorBits,
    wordExponent_eq n d positive denominator denominatorBits]

#print axioms wordQuotient_eq

end BuyAtBulkTight.WordRam
