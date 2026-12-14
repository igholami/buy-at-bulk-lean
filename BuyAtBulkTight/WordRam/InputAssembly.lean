import BuyAtBulkTight.WordRam.QuotientEncoding

/-! Exact assembly of the scanned input exponents and the short quotient. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def signedDifference (a b : ℕ) : ℕ :=
  if a < b then 2 * (b - a) + 1 else 2 * (a - b)

theorem signedDifference_eq (a b : ℕ) : signedDifference a b = signedCode ((a : ℤ) - b) := by
  by_cases less : a < b
  · have difference : (a : ℤ) - b = -((b - a : ℕ) : ℤ) := by omega
    simp [signedDifference, less, signedCode, difference]
  · have difference : (a : ℤ) - b = ((a - b : ℕ) : ℤ) := by omega
    simp [signedDifference, less, signedCode, difference]

theorem signedDifference_le (a b : ℕ) : signedDifference a b ≤ 2 * (a + b) + 1 := by
  unfold signedDifference
  split_ifs <;> omega

/-- A bound for every intermediate of the scan/quotient/exponent assembly. -/
def inputWordBudget (bitCount : ℕ) : ℕ := 2 ^ 56 + 2 ^ 20 * (bitCount + 100)

theorem inputWordBudget_fits (bitCount inputBits problemSize : ℕ) (inputBound : bitCount ≤ inputBits) :
    inputWordBudget bitCount < 2 ^ (wordLength inputBits problemSize + 60) := by
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + problemSize)
  change 2 + inputBits + problemSize ≤ 2 ^ wordLength inputBits problemSize at words
  rw [pow_add]
  unfold inputWordBudget
  norm_num
  nlinarith

theorem inputWordWidth_linear (inputBits problemSize : ℕ) :
    wordLength inputBits problemSize + 60 ≤ 61 * wordLength inputBits problemSize := by
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + problemSize)
  change 2 + inputBits + problemSize ≤ 2 ^ wordLength inputBits problemSize at words
  have positive : 0 < wordLength inputBits problemSize := by
    by_contra zero
    have equal : wordLength inputBits problemSize = 0 := by omega
    simp only [equal, pow_zero] at words
    omega
  omega

theorem assembly_working_bounds (lenN lenD code total : ℕ)
    (lengths : lenN + lenD ≤ total) (shortCode : code < 2 ^ 24) :
    let a := (lenN - 18) + code / 2 ^ 18
    let b := (lenD - 18) + 36
    a ≤ total + 99 ∧ b ≤ total + 99 ∧
      2 * (b - a) + 1 ≤ 2 * total + 199 ∧ 2 * (a - b) ≤ 2 * total + 198 ∧
      code % 2 ^ 18 + 2 ^ 18 * (2 * (b - a) + 1) < 2 ^ 20 * (total + 100) ∧
      code % 2 ^ 18 + 2 ^ 18 * (2 * (a - b)) < 2 ^ 20 * (total + 100) := by
  have quotient : code / 2 ^ 18 < 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 18)).mpr (by simpa using shortCode)
  have remainder := Nat.mod_lt code (by decide : 0 < 2 ^ 18)
  dsimp only
  norm_num at quotient remainder ⊢
  omega

def assembledCode (numerator denominator : PrefixScan) : ℕ :=
  if numerator.length = 0 then 0 else
    let q := quotientWordCode (numerator.mantissa + numerator.sticky) denominator.mantissa
    q % 2 ^ 18 + 2 ^ 18 * signedDifference
      ((numerator.length - 18) + q / 2 ^ 18) ((denominator.length - 18) + 36)

theorem assembledCode_reference (n d : ℕ) (denominator : 0 < d) :
    assembledCode (scanReference n) (scanReference d) = (roundInput n d).encode18 := by
  by_cases zero : n = 0
  · simp [zero, assembledCode, scanReference, roundInput, roundRatio, Dyadic.encode18,
      Dyadic.zero, signedCode]
  · have positive := Nat.pos_of_ne_zero zero
    have numeratorPositive := leadingUp_pos 18 n (by decide) positive
    have denominatorPositive := leadingDown_pos 18 d (by decide) denominator
    have denominatorBits := leadingDown_lt 18 d
    let q := quotientWordCode (leadingUp 18 n) (leadingDown 18 d)
    have qPositive : 0 < q := by
      have mantissa := (wordOutputMantissa_bounds _ _ numeratorPositive denominatorPositive denominatorBits).1
      dsimp [q, quotientWordCode]
      rw [ite_eq_right numeratorPositive.ne']
      omega
    have decoded := quotientWordCode_decode _ _ numeratorPositive denominatorPositive denominatorBits
    have mantissa : (roundQuotient 18 (leadingUp 18 n) (leadingDown 18 d)).mantissa = q % 2 ^ 18 := by
      rw [← decoded]
      simp only [decodeQuotientWord, show quotientWordCode (leadingUp 18 n) (leadingDown 18 d) = q from rfl,
        ite_eq_right qPositive.ne']
    have exponent : (roundQuotient 18 (leadingUp 18 n) (leadingDown 18 d)).exponent =
        ((q / 2 ^ 18 : ℕ) : ℤ) - 36 := by
      rw [← decoded]
      simp only [decodeQuotientWord, show quotientWordCode (leadingUp 18 n) (leadingDown 18 d) = q from rfl,
        ite_eq_right qPositive.ne']
    change (if n.size = 0 then 0 else q % 2 ^ 18 + 2 ^ 18 *
      signedDifference ((n.size - 18) + q / 2 ^ 18) ((d.size - 18) + 36)) = _
    have nonempty : n.size ≠ 0 := (Nat.size_pos.mpr positive).ne'
    rw [ite_eq_right nonempty, signedDifference_eq]
    simp only [roundInput, inputPrecision, roundRatio, ite_eq_right zero, Dyadic.shift, Dyadic.encode18]
    rw [mantissa, exponent]
    congr 3
    simp only [inputExponent, discardedBits, Nat.cast_add, Nat.cast_ofNat]
    omega

theorem assembledCode_correct (numerator denominator : List ℕ)
    (numeratorDigits : BinaryDigits numerator) (denominatorDigits : BinaryDigits denominator)
    (positiveDenominator : 0 < binaryValue denominator) :
    assembledCode (scanBits numerator) (scanBits denominator) =
      (roundInput (binaryValue numerator) (binaryValue denominator)).encode18 := by
  rw [scanBits_correct numerator numeratorDigits, scanBits_correct denominator denominatorDigits]
  exact assembledCode_reference _ _ positiveDenominator

theorem assembledCode_bits (numerator denominator : List ℕ)
    (numeratorDigits : BinaryDigits numerator) (denominatorDigits : BinaryDigits denominator)
    (positiveDenominator : 0 < binaryValue denominator) (inputBits problemSize : ℕ)
    (inputBound : numerator.length + denominator.length ≤ inputBits) :
    (assembledCode (scanBits numerator) (scanBits denominator)).size ≤
      wordLength inputBits problemSize + 25 := by
  rw [assembledCode_correct numerator denominator numeratorDigits denominatorDigits positiveDenominator]
  apply roundInput_code_bits _ _ inputBits problemSize positiveDenominator
  have first := binaryValue_size_le numerator numeratorDigits
  have second := binaryValue_size_le denominator denominatorDigits
  omega

#print axioms assembledCode_correct
#print axioms assembledCode_bits

end BuyAtBulkTight.WordRam
