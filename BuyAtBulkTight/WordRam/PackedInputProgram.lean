import BuyAtBulkTight.WordRam.PackedBinaryInput
import BuyAtBulkTight.External.WordRAM.Std.Array

/-! A linear-time unpacking pass for the original packed input.  It reads the
declared original bit length, including leading zero digits, and never scans
the final word's low padding as if it belonged to the input. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def unpackInput (source, output, length, width) {
  for i in 0 .. length {
    mem[output + i] := (mem[source + i / width] >>> (width - 1 - i % width)) % 2
  }
  return 0
}

def unpackInputSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (words, old, length, width) args => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, length, width] ∧ 0 < width ∧ 2 < 2 ^ w ∧
      length ≤ width * words.length ∧ old.length = length⌝ *
      Assn.list source words * Assn.list output old
  post := fun (words, _, length, width) args value => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, length, width] ∧ value = 0⌝ *
      Assn.list source words * Assn.list output (unpackBinary width words length)

theorem unpackInput_meets {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some unpackInput) :
    Meets w p f ((unpackInputSpec w).withCost fun x _ => 80 * x.2.2.1 + 50) := by
  sep_enter ⟨words, old, length, width⟩
  have positive : 0 < width := by assumption
  have covers : length ≤ width * words.length := by assumption
  have oldLength : old.length = length := by assumption
  have outputLength : (unpackBinary width words length).length = length := unpackBinary_length _ _ _
  sep_for fun i => ⟨[source, output, length, width, i], i ≤ length, 60 * (length - i) + 10,
    [Assn.list source words,
      Assn.list output ((unpackBinary width words length).take i ++ old.drop i)]⟩
  · have wordIndex : i / width < words.length :=
      (Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [Nat.mul_comm] using hhi.trans_le covers)
    have bufferLength : ((unpackBinary width words length).take i ++ old.drop i).length = length := by
      simp only [List.length_append, List.length_take, outputLength, List.length_drop, oldLength]
      omega
    have remainder := Nat.mod_lt i positive
    have digit := Nat.mod_lt (words[i / width] / 2 ^ (width - 1 - i % width)) (by decide : 0 < 2)
    sep_run
    apply Std.set_take_append_drop (by simpa only [outputLength] using hhi)
      (by omega)
    simp only [unpackBinary, List.getElem_ofFn, List.getD_eq_getElem _ _ wordIndex,
      Nat.shiftRight_eq_div_pow]
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

theorem unpackInput_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some unpackInput) :
    MeetsO w p f (unpackInputSpec w) (fun x _ => x.2.2.1 + 1) :=
  MeetsO.of_meets (unpackInput_meets placed) (by wram_dominated)

theorem unpackInput_noRand : unpackInput.NoRand := by decide

def packedUnpackProgram : Program := ⟨[unpackInput]⟩

theorem packedUnpackProgram_meets (w : ℕ) :
    Meets w packedUnpackProgram 0 ((unpackInputSpec w).withCost fun x _ => 80 * x.2.2.1 + 50) :=
  unpackInput_meets (by rfl)

#print axioms unpackInput_meets
#print axioms packedUnpackProgram_meets

end BuyAtBulkTight.WordRam
