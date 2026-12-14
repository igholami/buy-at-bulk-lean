import BuyAtBulkTight.WordRam.InputRoundProgram
import BuyAtBulkTight.WordRam.RawBinaryInput

/-!
# Closed word-RAM binary-input rounder

The input representation here is a pair of MSB-first digit arrays, one binary
digit in each word, with two disjoint three-word scratch arrays.  A packed-input
unpacking procedure is a separate execution obligation; no cost for unpacking
is silently included in this contract.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

/-- A closed program: every procedure called by the entry point is included. -/
def binaryInputProgram : Program :=
  ⟨[roundBinaryInput 1 2 3, inputScan, quotientRound 4, packInputExponent, Std.bitLength]⟩

theorem binaryInputProgram_meets (w : ℕ) :
    Meets w binaryInputProgram 0 ((roundBinaryInputSpec w).withCost fun x _ =>
      100 * (x.1.length + x.2.1.length) + 1500) :=
  roundBinaryInput_meets (p := binaryInputProgram) (f := 0) (scan := 1)
    (quotient := 2) (pack := 3) (bl := 4) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

theorem binaryInputProgram_meetsO (w : ℕ) :
    MeetsO w binaryInputProgram 0 (roundBinaryInputSpec w)
      (fun x _ => x.1.length + x.2.1.length + 1) :=
  roundBinaryInput_meetsO (p := binaryInputProgram) (f := 0) (scan := 1)
    (quotient := 2) (pack := 3) (bl := 4) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

theorem binaryInputProgram_deterministic : binaryInputProgram.IsDeterministic := by
  intro body belongs
  change body ∈ [roundBinaryInput 1 2 3, inputScan, quotientRound 4,
    packInputExponent, Std.bitLength] at belongs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl
  · exact roundBinaryInput_noRand 1 2 3
  · exact inputScan_noRand
  · exact quotientRound_noRand 4
  · exact packInputExponent_noRand
  · decide

def binaryRatioSpec (w : ℕ) (q : BinaryRatio) : Spec (List ℕ × List ℕ) where
  pre := fun (outN, outD) args =>
    (roundBinaryInputSpec w).pre (q.numerator, q.denominator, outN, outD) args
  post := fun _ args v => ⨆ (pn : ℕ) (pd : ℕ) (tn : ℕ) (td : ℕ),
    ⌜args = [pn, q.numerator.length, pd, q.denominator.length, tn, td] ∧ v = q.code⌝ *
      Assn.list pn q.numerator * Assn.list pd q.denominator *
      Assn.list tn [(scanReference (binaryValue q.numerator)).mantissa,
        (scanReference (binaryValue q.numerator)).length, (scanReference (binaryValue q.numerator)).sticky] *
      Assn.list td [(scanReference (binaryValue q.denominator)).mantissa,
        (scanReference (binaryValue q.denominator)).length, (scanReference (binaryValue q.denominator)).sticky]

/-- The returned word is the very code used by `roundRawGraph`'s coefficients. -/
theorem binaryInputProgram_raw_meets (w : ℕ) (q : BinaryRatio) :
    Meets w binaryInputProgram 0 ((binaryRatioSpec w q).withCost fun _ _ =>
      100 * q.bitCount + 1500) := by
  obtain ⟨body, placed, correct⟩ := binaryInputProgram_meets w
  refine ⟨body, placed, ?_⟩
  rintro ⟨outN, outD⟩ args
  simpa only [Spec.withCost, binaryRatioSpec, roundBinaryInputSpec, BinaryRatio.code_eq,
    BinaryRatio.rounded, BinaryRatio.bitCount] using
      correct (q.numerator, q.denominator, outN, outD) args

theorem binaryInputProgram_raw_meetsO (w : ℕ) (q : BinaryRatio) :
    MeetsO w binaryInputProgram 0 (binaryRatioSpec w q) (fun _ _ => q.bitCount + 1) :=
  MeetsO.of_meets (binaryInputProgram_raw_meets w q) (by wram_dominated)

#print axioms binaryInputProgram_meets
#print axioms binaryInputProgram_deterministic
#print axioms binaryInputProgram_raw_meets

end BuyAtBulkTight.WordRam
