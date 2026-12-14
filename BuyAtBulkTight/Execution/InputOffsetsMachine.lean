import BuyAtBulkTight.Execution.InputSegments
import BuyAtBulkTight.External.WordRAM.Std.Array

/-!
# Executed construction of input-path offsets

The source lengths remain unchanged. The program copies them after an initial
zero and invokes the verified in-place prefix-sum loop. The resulting array has
one entry per path plus its final end offset; its entries are exactly the offsets
used by the segment-transport theorem. All additions fit by the total input-size
bound, rather than by bounds on each length in isolation.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

open WordRAM WordRAM.Sep

def pathOffsets (lengths : List Nat) : List Nat := WordRAM.Std.prefixSumList (0 :: lengths)

@[simp] theorem pathOffsets_length (lengths : List Nat) : (pathOffsets lengths).length = lengths.length + 1 := by
  simp [pathOffsets]

theorem pathOffsets_getElem (lengths : List Nat) {i : Nat} (hi : i ≤ lengths.length) :
    (pathOffsets lengths)[i]'(by simp; omega) = (lengths.take i).sum := by
  unfold pathOffsets
  rw [WordRAM.Std.getElem_prefixSumList]
  simp

theorem pathOffsets_segment (segments : List (List Nat)) {i : Nat} (hi : i ≤ segments.length) :
    (pathOffsets (segments.map List.length))[i]'(by simp; omega) = segmentOffset segments i := by
  rw [pathOffsets_getElem _ (by simpa using hi), segmentOffset_eq_sum]

wram_def buildSegmentOffsets (copier summer : Nat) (source, count, out) {
  mem[out] := 0
  ignored := copier(source, out + 1, count)
  ignored := summer(out, count + 1)
  return mem[out + count]
}

def offsetsSpec (w : Nat) : Spec (List Nat × List Nat) where
  pre := fun (lengths, old) args => ⨆ (source : Nat) (out : Nat),
    ⌜args = [source, lengths.length, out] ∧ old.length = lengths.length + 1 ∧
      lengths.sum < 2 ^ w ∧ out + old.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source lengths * Assn.list out old
  post := fun (lengths, _) args value => ⨆ (source : Nat) (out : Nat),
    ⌜args = [source, lengths.length, out] ∧ value = lengths.sum⌝ *
      Assn.list source lengths * Assn.list out (pathOffsets lengths)

theorem buildSegmentOffsets_meets {w : Nat} {program : Program} {proc copier summer : Nat}
    (hp : program.procs[proc]? = some (buildSegmentOffsets copier summer))
    (hc : program.procs[copier]? = some WordRAM.Std.copy)
    (hs : program.procs[summer]? = some WordRAM.Std.prefixSums) :
    Meets w program proc ((offsetsSpec w).withCost fun input _ => 50 * input.1.length + 100) := by
  have hcopy := WordRAM.Std.copy_meets (w := w) hc
  have hsum := WordRAM.Std.prefixSums_meets (w := w) hs
  sep_enter ⟨lengths, old⟩ with hlen htotal hroom hcap
  cases old with
  | nil => simp at hlen
  | cons first rest =>
    have hrest : rest.length = lengths.length := by simpa using hlen
    have houtlen : (WordRAM.Std.prefixSumList (0 :: lengths)).length = lengths.length + 1 := by simp
    have hoff : (pathOffsets lengths)[lengths.length]'(by simp) = lengths.sum := by
      simpa using pathOffsets_getElem lengths (i := lengths.length) le_rfl
    simp only [offsetsSpec, Spec.withCost, List.length_cons] at *
    sep_apply Assn.list_cons out first rest
    sep_step
    sep_step from (lengths, rest)
    sep_apply (Assn.list_cons out 0 lengths).symm
    sep_step from (0 :: lengths)
    sep_run
    simpa using htotal

def offsetsProgram : Program := ⟨[buildSegmentOffsets 1 2, WordRAM.Std.copy, WordRAM.Std.prefixSums]⟩

theorem offsetsProgram_correct (w : Nat) :
    Meets w offsetsProgram 0 ((offsetsSpec w).withCost fun input _ => 50 * input.1.length + 100) :=
  buildSegmentOffsets_meets (copier := 1) (summer := 2)
    (by simp [offsetsProgram]) (by simp [offsetsProgram]) (by simp [offsetsProgram])

theorem offsetsProgram_deterministic : offsetsProgram.IsDeterministic := by
  simp [offsetsProgram, Program.IsDeterministic, buildSegmentOffsets, WordRAM.Std.copy,
    WordRAM.Std.prefixSums, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.CompactIntervals
