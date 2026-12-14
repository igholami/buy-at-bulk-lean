import BuyAtBulkTight.Execution.RationalMassQuantile

/-!
# Polynomial-bit words for sorting, quantile search and retained-ID output

The bound charges both numerator and denominator of every length and mass, as
well as the supplied retention fraction. In particular the cumulative search
products are bounded from these original fields, not from an assumed machine
answer. These are Section 10 arithmetic words.
-/

namespace BuyAtBulkTight.Execution.ExactRational

def quantileInputBits (lengths masses : List Fraction) (retention : Fraction) : Nat :=
  inputBits lengths + inputBits masses + binaryWidth retention.numerator + binaryWidth retention.denominator

def quantileWordSize (lengths masses : List Fraction) (retention : Fraction) : Nat :=
  quantileInputBits lengths masses retention + lengths.length + 16

theorem denominator_mul_lt_bits (qs : List Fraction) (x : Nat) :
    commonDenominator qs * x < 2 ^ (inputBits qs + binaryWidth x) := by
  have hD := commonDenominator_le_bits qs
  have hDI : commonDenominator qs ≤ 2 ^ inputBits qs :=
    hD.trans (Nat.pow_le_pow_right (by decide) (by unfold inputBits; omega))
  calc
    commonDenominator qs * x ≤ 2 ^ inputBits qs * x := Nat.mul_le_mul_right _ hDI
    _ < 2 ^ inputBits qs * 2 ^ binaryWidth x :=
      Nat.mul_lt_mul_of_pos_left (lt_binaryWidth x) (by positivity)
    _ = _ := (pow_add _ _ _).symm

theorem lengthSortWordSize_le_quantile (lengths masses : List Fraction) (retention : Fraction) :
    rationalSortWordSize lengths ≤ quantileWordSize lengths masses retention := by
  unfold rationalSortWordSize quantileWordSize quantileInputBits
  omega

theorem massSortWordSize_le_quantile (lengths masses : List Fraction) (retention : Fraction)
    (hlen : masses.length = lengths.length) :
    rationalSortWordSize masses ≤ quantileWordSize lengths masses retention := by
  unfold rationalSortWordSize quantileWordSize quantileInputBits
  omega

theorem rationalMassTarget_fits (lengths masses : List Fraction) (retention : Fraction) :
    rationalMassTarget masses retention < 2 ^ quantileWordSize lengths masses retention := by
  have hh := denominator_mul_lt_bits masses retention.numerator
  rw [mul_comm] at hh
  exact hh.trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold quantileWordSize quantileInputBits; omega))

theorem rationalMassTotal_fits (lengths masses : List Fraction) (retention : Fraction) :
    commonDenominator masses * retention.denominator < 2 ^ quantileWordSize lengths masses retention :=
  (denominator_mul_lt_bits masses retention.denominator).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold quantileWordSize quantileInputBits; omega))

theorem retention_denominator_fits (lengths masses : List Fraction) (retention : Fraction) :
    retention.denominator < 2 ^ quantileWordSize lengths masses retention :=
  (lt_binaryWidth retention.denominator).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold quantileWordSize quantileInputBits; omega))

theorem quantile_address_capacity (lengths masses : List Fraction) (retention : Fraction) :
    64 * (lengths.length + 1) < 2 ^ quantileWordSize lengths masses retention :=
  (rational_address_capacity lengths).trans_le
    (Nat.pow_le_pow_right (by decide) (lengthSortWordSize_le_quantile lengths masses retention))

theorem quantileWordSize_le_inputBits (lengths masses : List Fraction) (retention : Fraction) :
    quantileWordSize lengths masses retention ≤ 2 * quantileInputBits lengths masses retention + 16 := by
  have hn := listBits_ge_length (numerators lengths)
  have hlen : (numerators lengths).length = lengths.length := by simp [numerators]
  rw [hlen] at hn
  unfold quantileWordSize quantileInputBits inputBits
  omega

end BuyAtBulkTight.Execution.ExactRational
