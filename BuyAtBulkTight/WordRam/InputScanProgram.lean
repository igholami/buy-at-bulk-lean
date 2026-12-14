import BuyAtBulkTight.WordRam.BinaryInputScan
import BuyAtBulkTight.External.WordRAM.Std.Array

/-!
# The binary input scan on the word RAM

The program reads each input bit once.  It writes its eighteen-bit mantissa,
significant length, and sticky bit to three output words.  The specification
uses the exact leading bits and remainder of the arbitrary-precision integer;
`scanBits` supplies the invariant connecting it to the instruction sequence.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def inputScan (pa, k, po) {
  mantissa := 0
  significant := 0
  sticky := 0
  for i in 0 .. k {
    digit := mem[pa + i]
    if significant + digit {
      if significant < 18 {
        mantissa := 2 * mantissa + digit
      } else {
        if digit {
          sticky := 1
        }
      }
      significant := significant + 1
    }
    digit := 0
  }
  mem[po] := mantissa
  mem[po + 1] := significant
  mem[po + 2] := sticky
  return 0
}

def inputScanSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (bits, output) args => ⨆ (pa : ℕ) (po : ℕ),
    ⌜args = [pa, bits.length, po] ∧ BinaryDigits bits ∧ output.length = 3 ∧ 2 ^ 19 < 2 ^ w⌝ *
      Assn.list pa bits * Assn.list po output
  post := fun (bits, _) args v => ⨆ (pa : ℕ) (po : ℕ),
    ⌜args = [pa, bits.length, po] ∧ v = 0⌝ * Assn.list pa bits *
      Assn.list po [(scanReference (binaryValue bits)).mantissa,
        (scanReference (binaryValue bits)).length, (scanReference (binaryValue bits)).sticky]

theorem inputScan_meets {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some inputScan) :
    Meets w p f ((inputScanSpec w).withCost fun x _ => 100 * x.1.length + 100) := by
  sep_enter ⟨bits, output⟩
  have valid : BinaryDigits bits := by assumption
  have width : 2 ^ 19 < 2 ^ w := by assumption
  sep_run
  sep_for fun i => ⟨[pa, bits.length, po,
      (scanBits (bits.take i)).mantissa, (scanBits (bits.take i)).length,
      (scanBits (bits.take i)).sticky, i, 0], i ≤ bits.length,
    80 * (bits.length - i) + 60, [Assn.list pa bits, Assn.list po output]⟩
  · have current := scanBits_bounds (bits.take i) (valid.take i)
    have next := scanBits_take_succ bits i hhi
    have digitBound := valid bits[i] (List.getElem_mem hhi)
    simp only [List.length_take, Nat.min_eq_left hhi.le] at current
    simp only [scanStep] at next
    split_ifs at next <;> sep_run
  · sep_run
    rw [List.take_length, scanBits_correct bits valid,
      List.eq_getElem_of_length_eq_three output h_1]
    rfl

theorem inputScan_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some inputScan) :
    MeetsO w p f (inputScanSpec w) (fun x _ => x.1.length + 1) :=
  MeetsO.of_meets (inputScan_meets placed) (by wram_dominated)

theorem inputScan_noRand : inputScan.NoRand := by decide

/-- A constant additive enlargement of the paper's word parameter suffices. -/
theorem inputScan_wordWidth (inputBits problemSize : ℕ) :
    2 ^ 19 < 2 ^ (wordLength inputBits problemSize + 20) := by
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

#print axioms inputScan_meets
#print axioms inputScan_meetsO
#print axioms inputScan_noRand

end BuyAtBulkTight.WordRam
