import BuyAtBulkTight.WordRam.PackedRawInput

/-! A packed input contract using the paper's word parameter.  The declared
original bit count alone supplies every arithmetic-width hypothesis of the
closed raw input rounder. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def paperPackedInputSpec (inputBits problemSize : ℕ) (q : BinaryRatio) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (oldDigitsN, oldDigitsD, oldN, oldD) args =>
    ⨆ (pn : ℕ) (pd : ℕ) (dn : ℕ) (dd : ℕ) (tn : ℕ) (td : ℕ),
    ⌜args = [pn, q.numerator.length, pd, q.denominator.length, wordLength inputBits problemSize,
        dn, dd, tn, td] ∧ oldDigitsN.length = q.numerator.length ∧
      oldDigitsD.length = q.denominator.length ∧ oldN.length = 3 ∧ oldD.length = 3⌝ *
      Assn.list pn (packBinary (wordLength inputBits problemSize) q.numerator) *
      Assn.list pd (packBinary (wordLength inputBits problemSize) q.denominator) *
      Assn.list dn oldDigitsN * Assn.list dd oldDigitsD * Assn.list tn oldN * Assn.list td oldD
  post := (packedBinaryRatioSpec (wordLength inputBits problemSize + 60)
    (wordLength inputBits problemSize) q).post

theorem packedBinaryInputProgram_paper_meets (inputBits problemSize : ℕ) (q : BinaryRatio)
    (input : q.bitCount ≤ inputBits) :
    Meets (wordLength inputBits problemSize + 60) packedBinaryInputProgram 0
      ((paperPackedInputSpec inputBits problemSize q).withCost fun _ _ => 200 * q.bitCount + 2000) := by
  have validN := q.numerator_digits
  have validD := q.denominator_digits
  have positiveDenominator := q.denominator_positive
  have linear := inputWordWidth_linear inputBits problemSize
  have positiveWidth : 0 < wordLength inputBits problemSize := by omega
  have fits := inputWordBudget_fits q.bitCount inputBits problemSize input
  obtain ⟨body, placed, triples⟩ := packedBinaryInputProgram_raw_meets
    (wordLength inputBits problemSize + 60) (wordLength inputBits problemSize) q
  refine ⟨body, placed, ?_⟩
  rintro ⟨oldDigitsN, oldDigitsD, oldN, oldD⟩ args
  apply (triples (oldDigitsN, oldDigitsD, oldN, oldD) args).mono_pre
  intro registers
  dsimp only [Spec.withCost, paperPackedInputSpec, packedBinaryRatioSpec, roundPackedInputSpec]
  sep_entail

theorem packedBinaryInputProgram_paper_meetsO (inputBits problemSize : ℕ) (q : BinaryRatio)
    (input : q.bitCount ≤ inputBits) :
    MeetsO (wordLength inputBits problemSize + 60) packedBinaryInputProgram 0
      (paperPackedInputSpec inputBits problemSize q) (fun _ _ => q.bitCount + 1) :=
  MeetsO.of_meets (packedBinaryInputProgram_paper_meets inputBits problemSize q input) (by wram_dominated)

theorem packedBinaryInputProgram_paper_cost (inputBits : ℕ) (q : BinaryRatio)
    (input : q.bitCount ≤ inputBits) : 200 * q.bitCount + 2000 ≤ 2200 * (inputBits + 1) := by omega

#print axioms packedBinaryInputProgram_paper_meets
#print axioms packedBinaryInputProgram_paper_meetsO

end BuyAtBulkTight.WordRam
