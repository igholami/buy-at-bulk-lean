import BuyAtBulkTight.WordRam.BoundedQuotient

/-! A 24-bit output code for the bounded quotient subroutine. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def wordOutputMantissa (n d : ℕ) : ℕ :=
  if wordMantissa n d = 2 ^ 18 then 2 ^ 17 else wordMantissa n d

def wordOutputShift (n d : ℕ) : ℕ :=
  quotientDiscard n d + if wordMantissa n d = 2 ^ 18 then 1 else 0

def quotientWordCode (n d : ℕ) : ℕ :=
  if n = 0 then 0 else wordOutputMantissa n d + 2 ^ 18 * wordOutputShift n d

def decodeQuotientWord (code : ℕ) : Dyadic :=
  if code = 0 then Dyadic.zero else ⟨code % 2 ^ 18, ((code / 2 ^ 18 : ℕ) : ℤ) - 36⟩

theorem wordQuotient_fields (n d : ℕ) :
    wordQuotient n d = ⟨wordOutputMantissa n d, (wordOutputShift n d : ℤ) - 36⟩ := by
  unfold wordQuotient Dyadic.normalize wordOutputMantissa wordOutputShift wordExponent
  split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] <;> congr 1 <;> omega

theorem wordMantissa_bounds (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (denominatorBits : d < 2 ^ 18) : 0 < wordMantissa n d ∧ wordMantissa n d ≤ 2 ^ 18 := by
  rw [wordMantissa_eq n d positive denominator denominatorBits]
  exact quotientMantissa_bounds 18 n d (by decide) positive denominator

theorem wordOutputMantissa_bounds (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (denominatorBits : d < 2 ^ 18) : 0 < wordOutputMantissa n d ∧ wordOutputMantissa n d < 2 ^ 18 := by
  have bound := wordMantissa_bounds n d positive denominator denominatorBits
  unfold wordOutputMantissa
  split_ifs <;> norm_num at * <;> omega

theorem wordOutputShift_le (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (numeratorBits : n ≤ 2 ^ 18) (denominatorBits : d < 2 ^ 18) :
    wordOutputShift n d ≤ 38 := by
  have bound := (quotientDiscard_bounds n d positive denominator numeratorBits denominatorBits).2
  unfold wordOutputShift
  split_ifs <;> omega

theorem quotientWordCode_decode (n d : ℕ) (positive : 0 < n) (denominator : 0 < d)
    (denominatorBits : d < 2 ^ 18) :
    decodeQuotientWord (quotientWordCode n d) = roundQuotient 18 n d := by
  have mantissa := wordOutputMantissa_bounds n d positive denominator denominatorBits
  have codePositive : 0 < wordOutputMantissa n d + 2 ^ 18 * wordOutputShift n d := by omega
  have quotient : (wordOutputMantissa n d + 2 ^ 18 * wordOutputShift n d) / 2 ^ 18 = wordOutputShift n d := by
    omega
  have remainder : (wordOutputMantissa n d + 2 ^ 18 * wordOutputShift n d) % 2 ^ 18 = wordOutputMantissa n d := by
    omega
  rw [quotientWordCode, ite_eq_right positive.ne', decodeQuotientWord, ite_eq_right codePositive.ne',
    quotient, remainder, ← wordQuotient_fields, wordQuotient_eq n d positive denominator denominatorBits]

theorem quotientWordCode_bits (n d : ℕ) (denominator : 0 < d)
    (numeratorBits : n ≤ 2 ^ 18) (denominatorBits : d < 2 ^ 18) :
    (quotientWordCode n d).size ≤ 24 := by
  by_cases zero : n = 0
  · simp [quotientWordCode, zero]
  · have positive := Nat.pos_of_ne_zero zero
    have mantissa := wordOutputMantissa_bounds n d positive denominator denominatorBits
    have shift := wordOutputShift_le n d positive denominator numeratorBits denominatorBits
    apply Nat.size_le.mpr
    unfold quotientWordCode
    rw [ite_eq_right zero]
    norm_num at mantissa ⊢
    omega

#print axioms quotientWordCode_decode
#print axioms quotientWordCode_bits

end BuyAtBulkTight.WordRam
