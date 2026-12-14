import BuyAtBulkTight.WordRam.PackedInputProgram
import BuyAtBulkTight.WordRam.InputRoundingMachine

/-! The packed-input entry point unpacks the two original bit strings and
then calls the verified significant-bit scans and quotient rounder.  It returns
the raw input's actual dyadic code without canonicalizing the rational. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def roundPackedInput (unpacker rounder : ℕ) (pn, kn, pd, kd, width, dn, dd, tn, td) {
  ignored := unpacker(pn, dn, kn, width)
  ignored := unpacker(pd, dd, kd, width)
  result := rounder(dn, kn, dd, kd, tn, td)
  return result
}

def roundPackedInputSpec (w width : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (ns, ds, oldDigitsN, oldDigitsD, oldN, oldD) args =>
    ⨆ (pn : ℕ) (pd : ℕ) (dn : ℕ) (dd : ℕ) (tn : ℕ) (td : ℕ),
    ⌜args = [pn, ns.length, pd, ds.length, width, dn, dd, tn, td] ∧
      BinaryDigits ns ∧ BinaryDigits ds ∧ 0 < binaryValue ds ∧ 0 < width ∧ width ≤ w ∧
      oldDigitsN.length = ns.length ∧ oldDigitsD.length = ds.length ∧
      oldN.length = 3 ∧ oldD.length = 3 ∧ inputWordBudget (ns.length + ds.length) < 2 ^ w⌝ *
      Assn.list pn (packBinary width ns) * Assn.list pd (packBinary width ds) *
      Assn.list dn oldDigitsN * Assn.list dd oldDigitsD * Assn.list tn oldN * Assn.list td oldD
  post := fun (ns, ds, _, _, _, _) args value =>
    ⨆ (pn : ℕ) (pd : ℕ) (dn : ℕ) (dd : ℕ) (tn : ℕ) (td : ℕ),
    ⌜args = [pn, ns.length, pd, ds.length, width, dn, dd, tn, td] ∧
      value = (roundInput (binaryValue ns) (binaryValue ds)).encode18⌝ *
      Assn.list pn (packBinary width ns) * Assn.list pd (packBinary width ds) *
      Assn.list dn ns * Assn.list dd ds *
      Assn.list tn [(scanReference (binaryValue ns)).mantissa,
        (scanReference (binaryValue ns)).length, (scanReference (binaryValue ns)).sticky] *
      Assn.list td [(scanReference (binaryValue ds)).mantissa,
        (scanReference (binaryValue ds)).length, (scanReference (binaryValue ds)).sticky]

theorem roundPackedInput_meets {w width : ℕ} {p : Program} {f unpacker rounder : ℕ}
    (placed : p.procs[f]? = some (roundPackedInput unpacker rounder))
    (unpackPlaced : p.procs[unpacker]? = some unpackInput)
    (roundCorrect : Meets w p rounder ((roundBinaryInputSpec w).withCost fun x _ =>
      100 * (x.1.length + x.2.1.length) + 1500)) :
    Meets w p f ((roundPackedInputSpec w width).withCost fun x _ =>
      200 * (x.1.length + x.2.1.length) + 2000) := by
  have unpackCorrect := unpackInput_meets (w := w) unpackPlaced
  sep_enter ⟨ns, ds, oldDigitsN, oldDigitsD, oldN, oldD⟩
  have validN : BinaryDigits ns := by assumption
  have validD : BinaryDigits ds := by assumption
  have positive : 0 < width := by assumption
  have budget : inputWordBudget (ns.length + ds.length) < 2 ^ w := by assumption
  have coversN : ns.length ≤ width * (packBinary width ns).length := by
    rw [packBinary_length]
    exact packedWordCount_covers width ns.length positive
  have coversD : ds.length ≤ width * (packBinary width ds).length := by
    rw [packBinary_length]
    exact packedWordCount_covers width ds.length positive
  have twoWord : 2 < 2 ^ w :=
    (by decide : 2 < (2 : ℕ) ^ 56).trans_le ((Nat.le_add_right _ _).trans budget.le)
  sep_step from (packBinary width ns, oldDigitsN, ns.length, width)
  simp only [unpackBinary_packBinary width ns validN positive]
  sep_step from (packBinary width ds, oldDigitsD, ds.length, width)
  simp only [unpackBinary_packBinary width ds validD positive]
  sep_step from (ns, ds, oldN, oldD)
  sep_run

def packedBinaryInputProgram : Program :=
  ⟨[roundPackedInput 1 2, unpackInput, roundBinaryInput 3 4 5,
    inputScan, quotientRound 6, packInputExponent, Std.bitLength]⟩

theorem packedBinaryInputProgram_meets (w width : ℕ) :
    Meets w packedBinaryInputProgram 0 ((roundPackedInputSpec w width).withCost fun x _ =>
      200 * (x.1.length + x.2.1.length) + 2000) := by
  have roundCorrect := roundBinaryInput_meets (w := w) (p := packedBinaryInputProgram)
    (f := 2) (scan := 3) (quotient := 4) (pack := 5) (bl := 6)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  exact roundPackedInput_meets (p := packedBinaryInputProgram) (f := 0)
    (unpacker := 1) (rounder := 2) (by rfl) (by rfl) roundCorrect

theorem packedBinaryInputProgram_meetsO (w width : ℕ) :
    MeetsO w packedBinaryInputProgram 0 (roundPackedInputSpec w width)
      (fun x _ => x.1.length + x.2.1.length + 1) :=
  MeetsO.of_meets (packedBinaryInputProgram_meets w width) (by wram_dominated)

theorem packedBinaryInputProgram_deterministic : packedBinaryInputProgram.IsDeterministic := by
  simp [packedBinaryInputProgram, Program.IsDeterministic, roundPackedInput, unpackInput,
    roundBinaryInput, inputScan, quotientRound, packInputExponent, Std.bitLength,
    Stmt.NoRand, forRange, forUp]

#print axioms packedBinaryInputProgram_meets
#print axioms packedBinaryInputProgram_deterministic

end BuyAtBulkTight.WordRam
