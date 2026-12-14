import BuyAtBulkTight.WordRam.PackedInputRounding

/-! The packed-input rounder returns the exact code used by `roundRawGraph`.
The word and address bounds refer to the original input bit count, including
leading zeros; no rational reduction or reconstruction of a large integer is
part of the machine program. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def packedBinaryRatioSpec (w width : ℕ) (q : BinaryRatio) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (oldDigitsN, oldDigitsD, oldN, oldD) args =>
    (roundPackedInputSpec w width).pre (q.numerator, q.denominator, oldDigitsN, oldDigitsD, oldN, oldD) args
  post := fun _ args value =>
    ⨆ (pn : ℕ) (pd : ℕ) (dn : ℕ) (dd : ℕ) (tn : ℕ) (td : ℕ),
    ⌜args = [pn, q.numerator.length, pd, q.denominator.length, width, dn, dd, tn, td] ∧ value = q.code⌝ *
      Assn.list pn (packBinary width q.numerator) * Assn.list pd (packBinary width q.denominator) *
      Assn.list dn q.numerator * Assn.list dd q.denominator *
      Assn.list tn [(scanReference (binaryValue q.numerator)).mantissa,
        (scanReference (binaryValue q.numerator)).length, (scanReference (binaryValue q.numerator)).sticky] *
      Assn.list td [(scanReference (binaryValue q.denominator)).mantissa,
        (scanReference (binaryValue q.denominator)).length, (scanReference (binaryValue q.denominator)).sticky]

theorem packedBinaryInputProgram_raw_meets (w width : ℕ) (q : BinaryRatio) :
    Meets w packedBinaryInputProgram 0 ((packedBinaryRatioSpec w width q).withCost fun _ _ =>
      200 * q.bitCount + 2000) := by
  obtain ⟨body, placed, correct⟩ := packedBinaryInputProgram_meets w width
  refine ⟨body, placed, ?_⟩
  rintro ⟨oldDigitsN, oldDigitsD, oldN, oldD⟩ args
  simpa only [Spec.withCost, packedBinaryRatioSpec, roundPackedInputSpec,
    BinaryRatio.code_eq, BinaryRatio.rounded, BinaryRatio.bitCount] using
      correct (q.numerator, q.denominator, oldDigitsN, oldDigitsD, oldN, oldD) args

theorem packedBinaryInputProgram_raw_meetsO (w width : ℕ) (q : BinaryRatio) :
    MeetsO w packedBinaryInputProgram 0 (packedBinaryRatioSpec w width q)
      (fun _ _ => q.bitCount + 1) :=
  MeetsO.of_meets (packedBinaryInputProgram_raw_meets w width q) (by wram_dominated)

def packedInputStorage (width : ℕ) (q : BinaryRatio) : ℕ :=
  (packBinary width q.numerator).length + (packBinary width q.denominator).length + q.bitCount + 6

theorem packedInputStorage_le (width : ℕ) (q : BinaryRatio) (positive : 0 < width) :
    packedInputStorage width q ≤ 2 * q.bitCount + 6 := by
  have numerator := packedWordCount_le width q.numerator.length positive
  have denominator := packedWordCount_le width q.denominator.length positive
  simp only [packedInputStorage, packBinary_length, BinaryRatio.bitCount]
  omega

theorem packedInputStorage_word (width inputBits problemSize : ℕ) (q : BinaryRatio)
    (positive : 0 < width) (input : q.bitCount ≤ inputBits) :
    packedInputStorage width q < 2 ^ (wordLength inputBits problemSize + 60) := by
  have storage := packedInputStorage_le width q positive
  have budget := inputWordBudget_fits q.bitCount inputBits problemSize input
  apply storage.trans_lt
  apply lt_trans _ budget
  unfold inputWordBudget
  norm_num
  omega

theorem packedInputData_words (inputBits problemSize : ℕ) (q : BinaryRatio) :
    ∀ value ∈ packBinary (wordLength inputBits problemSize) q.numerator ++
      packBinary (wordLength inputBits problemSize) q.denominator,
      value < 2 ^ (wordLength inputBits problemSize + 60) := by
  intro value member
  have wider : 2 ^ wordLength inputBits problemSize ≤ 2 ^ (wordLength inputBits problemSize + 60) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rcases List.mem_append.mp member with member | member
  · exact (packBinary_words _ _ q.numerator_digits value member).trans_le wider
  · exact (packBinary_words _ _ q.denominator_digits value member).trans_le wider

/-- Exact semantics of the code returned by the packed-input program. -/
theorem packedBinaryInputProgram_raw_semantics (q : BinaryRatio) (inputBits problemSize : ℕ)
    (input : q.bitCount ≤ inputBits) :
    q.value ≤ (Dyadic.decode18 q.code).value ∧
      (Dyadic.decode18 q.code).value ≤ inputFactor * q.value ∧
      ((Dyadic.decode18 q.code).value = 0 ↔ q.value = 0) ∧
      (Dyadic.decode18 q.code).mantissa.size ≤ 18 ∧
      (Dyadic.decode18 q.code).exponent.natAbs.size ≤ wordLength inputBits problemSize + 6 ∧
      q.code.size ≤ wordLength inputBits problemSize + 25 := by
  rw [q.decode_code]
  exact ⟨q.rounded_bounds.1, q.rounded_bounds.2, q.rounded_zero_iff, q.rounded_bits,
    q.rounded_exponent_bits inputBits problemSize input, q.code_bits inputBits problemSize input⟩

#print axioms packedBinaryInputProgram_raw_meets
#print axioms packedBinaryInputProgram_raw_semantics
#print axioms packedInputStorage_word

end BuyAtBulkTight.WordRam
