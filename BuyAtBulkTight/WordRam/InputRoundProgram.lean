import BuyAtBulkTight.WordRam.InputScanProgram
import BuyAtBulkTight.WordRam.QuotientProgram
import BuyAtBulkTight.WordRam.InputAssemblyProgram

/-! Composition of two scans, bounded quotient rounding, and exponent packing. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def roundBinaryInput (scan quotient pack : ℕ) (pn, kn, pd, kd, tn, td) {
  ignored := scan(pn, kn, tn)
  ignored := scan(pd, kd, td)
  nlength := mem[tn + 1]
  if nlength {
    upward := mem[tn] + mem[tn + 2]
    downward := mem[td]
    code := quotient(upward, downward)
    dlength := mem[td + 1]
    result := pack(nlength, dlength, code)
    return result
  } else {
    return 0
  }
}

def roundBinaryInputSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (ns, ds, outN, outD) args => ⨆ (pn : ℕ) (pd : ℕ) (tn : ℕ) (td : ℕ),
    ⌜args = [pn, ns.length, pd, ds.length, tn, td] ∧ BinaryDigits ns ∧ BinaryDigits ds ∧
      0 < binaryValue ds ∧ outN.length = 3 ∧ outD.length = 3 ∧
      inputWordBudget (ns.length + ds.length) < 2 ^ w⌝ *
      Assn.list pn ns * Assn.list pd ds * Assn.list tn outN * Assn.list td outD
  post := fun (ns, ds, _, _) args v => ⨆ (pn : ℕ) (pd : ℕ) (tn : ℕ) (td : ℕ),
    ⌜args = [pn, ns.length, pd, ds.length, tn, td] ∧
      v = (roundInput (binaryValue ns) (binaryValue ds)).encode18⌝ *
      Assn.list pn ns * Assn.list pd ds *
      Assn.list tn [(scanReference (binaryValue ns)).mantissa,
        (scanReference (binaryValue ns)).length, (scanReference (binaryValue ns)).sticky] *
      Assn.list td [(scanReference (binaryValue ds)).mantissa,
        (scanReference (binaryValue ds)).length, (scanReference (binaryValue ds)).sticky]

theorem roundBinaryInput_meets {w : ℕ} {p : Program} {f scan quotient pack bl : ℕ}
    (placed : p.procs[f]? = some (roundBinaryInput scan quotient pack))
    (scanPlaced : p.procs[scan]? = some inputScan)
    (quotientPlaced : p.procs[quotient]? = some (quotientRound bl))
    (packPlaced : p.procs[pack]? = some packInputExponent)
    (bitLengthPlaced : p.procs[bl]? = some Std.bitLength) :
    Meets w p f ((roundBinaryInputSpec w).withCost fun x _ =>
      100 * (x.1.length + x.2.1.length) + 1500) := by
  have scanCorrect := inputScan_meets (w := w) scanPlaced
  have quotientCorrect := quotientRound_meets (w := w) quotientPlaced bitLengthPlaced
  sep_enter ⟨ns, ds, outN, outD⟩
  have packingCorrect := packInputExponent_meets (w := w) (total := ns.length + ds.length) packPlaced
  have validN : BinaryDigits ns := by assumption
  have validD : BinaryDigits ds := by assumption
  have denominator : 0 < binaryValue ds := by assumption
  have budget : inputWordBudget (ns.length + ds.length) < 2 ^ w := by assumption
  have boundsN := scanBits_bounds ns validN
  have boundsD := scanBits_bounds ds validD
  rw [scanBits_correct ns validN] at boundsN
  rw [scanBits_correct ds validD] at boundsD
  have upwardBound := leadingUp_le 18 (binaryValue ns)
  change (scanReference (binaryValue ns)).mantissa + (scanReference (binaryValue ns)).sticky ≤ 2 ^ 18 at upwardBound
  have downwardPositive := leadingDown_pos 18 (binaryValue ds) (by decide) denominator
  change 0 < (scanReference (binaryValue ds)).mantissa at downwardPositive
  have downwardBound := leadingDown_lt 18 (binaryValue ds)
  change (scanReference (binaryValue ds)).mantissa < 2 ^ 18 at downwardBound
  have codeBound := Nat.size_le.mp (quotientWordCode_bits
    ((scanReference (binaryValue ns)).mantissa + (scanReference (binaryValue ns)).sticky)
    (scanReference (binaryValue ds)).mantissa downwardPositive upwardBound downwardBound)
  have assembly := assembledCode_reference (binaryValue ns) (binaryValue ds) denominator
  have width : 2 ^ 56 < 2 ^ w := by
    exact lt_of_le_of_lt (Nat.le_add_right _ _) budget
  norm_num [inputWordBudget] at budget
  dsimp only [roundBinaryInputSpec, Spec.withCost]
  rw [← assembly]
  sep_run
  · exact lt_of_le_of_lt (by decide : 2 ^ 19 ≤ 2 ^ 56) width
  · exact lt_of_le_of_lt (by decide : 2 ^ 19 ≤ 2 ^ 56) width
  · exact width
  · rw [hnlength, hdlength]
    exact Nat.add_le_add boundsN.2.1 boundsD.2.1
  · change nlength = (scanReference (binaryValue ns)).length at hnlength
    change dlength = (scanReference (binaryValue ds)).length at hdlength
    change downward = (scanReference (binaryValue ds)).mantissa at hdownward
    have nonzero : (scanReference (binaryValue ns)).length ≠ 0 := hnlength ▸ hcond
    simpa only [packedInputCode, assembledCode, ite_eq_right nonzero,
      hnlength, hdlength, hupward, hdownward] using hresult
  · change nlength = (scanReference (binaryValue ns)).length at hnlength
    have zero : (scanReference (binaryValue ns)).length = 0 := hnlength.symm.trans hcond
    simp only [assembledCode, zero, ite_true]

theorem roundBinaryInput_meetsO {w : ℕ} {p : Program} {f scan quotient pack bl : ℕ}
    (placed : p.procs[f]? = some (roundBinaryInput scan quotient pack))
    (scanPlaced : p.procs[scan]? = some inputScan)
    (quotientPlaced : p.procs[quotient]? = some (quotientRound bl))
    (packPlaced : p.procs[pack]? = some packInputExponent)
    (bitLengthPlaced : p.procs[bl]? = some Std.bitLength) :
    MeetsO w p f (roundBinaryInputSpec w) (fun x _ => x.1.length + x.2.1.length + 1) :=
  MeetsO.of_meets (roundBinaryInput_meets placed scanPlaced quotientPlaced packPlaced bitLengthPlaced)
    (by wram_dominated)

theorem roundBinaryInput_noRand (scan quotient pack : ℕ) :
    (roundBinaryInput scan quotient pack).NoRand := by
  simp [roundBinaryInput, Stmt.NoRand]

#print axioms roundBinaryInput_meets
#print axioms roundBinaryInput_meetsO

end BuyAtBulkTight.WordRam
