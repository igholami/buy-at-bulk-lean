import BuyAtBulkTight.WordRam.BinaryInputScan
import BuyAtBulkTight.WordRam.InputAssembly

/-!
# Raw binary input coefficients

The numerator and denominator are the bit strings actually supplied to the
machine.  They may have leading zeros or a common factor.  Rounding reads these
strings directly; neither this data contract nor its implementation requires
reducing the represented rational to canonical form.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

structure BinaryRatio where
  numerator : List ℕ
  denominator : List ℕ
  numerator_digits : BinaryDigits numerator
  denominator_digits : BinaryDigits denominator
  denominator_positive : 0 < binaryValue denominator

namespace BinaryRatio

def value (q : BinaryRatio) : ℚ :=
  (binaryValue q.numerator : ℚ) / binaryValue q.denominator

def bitCount (q : BinaryRatio) : ℕ := q.numerator.length + q.denominator.length

/-- This is the actual raw-input rounder, not canonical rational rounding. -/
def rounded (q : BinaryRatio) : Dyadic :=
  roundInput (binaryValue q.numerator) (binaryValue q.denominator)

/-- The code assembled from the two scan results and the short quotient. -/
def code (q : BinaryRatio) : ℕ :=
  assembledCode (scanBits q.numerator) (scanBits q.denominator)

theorem value_nonneg (q : BinaryRatio) : 0 ≤ q.value := by
  unfold value
  positivity

theorem rounded_bounds (q : BinaryRatio) :
    q.value ≤ q.rounded.value ∧ q.rounded.value ≤ inputFactor * q.value :=
  roundInput_bounds _ _ q.denominator_positive

theorem rounded_nonneg (q : BinaryRatio) : 0 ≤ q.rounded.value :=
  q.value_nonneg.trans q.rounded_bounds.1

theorem rounded_pos (q : BinaryRatio) (positive : 0 < q.value) : 0 < q.rounded.value :=
  positive.trans_le q.rounded_bounds.1

@[simp] theorem rounded_zero_iff (q : BinaryRatio) : q.rounded.value = 0 ↔ q.value = 0 := by
  constructor
  · intro zero
    exact le_antisymm (zero ▸ q.rounded_bounds.1) q.value_nonneg
  · intro zero
    have upper := q.rounded_bounds.2
    rw [zero, mul_zero] at upper
    exact le_antisymm upper q.rounded_nonneg

theorem rounded_bits (q : BinaryRatio) : q.rounded.mantissa.size ≤ 18 :=
  roundInput_bits _ _ q.denominator_positive

theorem code_eq (q : BinaryRatio) : q.code = q.rounded.encode18 :=
  assembledCode_correct _ _ q.numerator_digits q.denominator_digits q.denominator_positive

theorem decode_code (q : BinaryRatio) : Dyadic.decode18 q.code = q.rounded := by
  rw [q.code_eq]
  exact roundInput_code_roundtrip _ _ q.denominator_positive

theorem rounded_exponent_bits (q : BinaryRatio) (inputBits problemSize : ℕ)
    (size : q.bitCount ≤ inputBits) :
    q.rounded.exponent.natAbs.size ≤ wordLength inputBits problemSize + 6 := by
  apply roundInput_exponent_bits _ _ inputBits problemSize
  exact (Nat.add_le_add (binaryValue_size_le _ q.numerator_digits)
    (binaryValue_size_le _ q.denominator_digits)).trans size

theorem code_bits (q : BinaryRatio) (inputBits problemSize : ℕ)
    (size : q.bitCount ≤ inputBits) :
    q.code.size ≤ wordLength inputBits problemSize + 25 :=
  assembledCode_bits _ _ q.numerator_digits q.denominator_digits q.denominator_positive
    inputBits problemSize size

end BinaryRatio

#print axioms BinaryRatio.rounded_bounds
#print axioms BinaryRatio.decode_code
#print axioms BinaryRatio.code_bits

end BuyAtBulkTight.WordRam
