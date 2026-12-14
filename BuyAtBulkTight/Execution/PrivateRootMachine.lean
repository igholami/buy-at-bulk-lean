import BuyAtBulkTight.Execution.PrivateBranchesMachine
import BuyAtBulkTight.Execution.PrivateRootArrays

/-!
# Executed allocation of a private center root and its shared branches

The wrapper writes the root label and self-parent word, then calls the verified
branch constructor. The result is the same parent array as `OwnedParents.addPrivate`.
The start array supplies constant-time physical positions for shorter prefixes.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

wram_def writePrivate (branches : Nat)
    (source, sourceLength, lows, highs, directions, slots, labelsOut, parentsOut, startsOut, first, label) {
  mem[labelsOut] := label
  mem[parentsOut] := first
  finish := branches(source, sourceLength, lows, highs, directions, slots,
    labelsOut + 1, parentsOut + 1, startsOut, first + 1, first)
  return finish
}

def privateSpec (w : Nat) : Spec BranchInput where
  pre := fun input args =>
    ⨆ (source : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (startsOut : Nat) (first : Nat) (label : Nat),
    ⌜args = [source, input.source.length, lo, hi, dir, input.intervals.length,
        labelsOut, parentsOut, startsOut, first, label] ∧
      input.oldLabels.length = 1 + total input.intervals ∧ input.oldParents.length = 1 + total input.intervals ∧
      input.oldStarts.length = input.intervals.length ∧
      (∀ d ∈ input.intervals, d.Valid input.source) ∧
      lo + input.intervals.length < 2 ^ w ∧ hi + input.intervals.length < 2 ^ w ∧
      dir + input.intervals.length < 2 ^ w ∧ startsOut + input.intervals.length < 2 ^ w ∧
      labelsOut + 1 + total input.intervals < 2 ^ w ∧ parentsOut + 1 + total input.intervals < 2 ^ w ∧
      first + 1 + total input.intervals < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source input.source * Assn.list lo (lows input.intervals) *
      Assn.list hi (highs input.intervals) * Assn.list dir (directions input.intervals) *
      Assn.list labelsOut input.oldLabels * Assn.list parentsOut input.oldParents *
      Assn.list startsOut input.oldStarts
  post := fun input args value =>
    ⨆ (source : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (startsOut : Nat) (first : Nat) (label : Nat),
    ⌜args = [source, input.source.length, lo, hi, dir, input.intervals.length,
        labelsOut, parentsOut, startsOut, first, label] ∧ value = first + 1 + total input.intervals⌝ *
      Assn.list source input.source * Assn.list lo (lows input.intervals) *
      Assn.list hi (highs input.intervals) * Assn.list dir (directions input.intervals) *
      Assn.list labelsOut (label :: expand input.source input.intervals) *
      Assn.list parentsOut (first :: branchParents (first + 1) first input.intervals) *
      Assn.list startsOut (branchStarts (first + 1) input.intervals)

def privateCost (input : BranchInput) : Nat :=
  400 * total input.intervals + 200 * input.intervals.length + 100

theorem writePrivate_meets {w : Nat} {program : Program} {proc branches copier reader : Nat}
    (hp : program.procs[proc]? = some (writePrivate branches))
    (hb : program.procs[branches]? = some (writeBranches branches copier))
    (hc : program.procs[copier]? = some (copyMiddle reader))
    (hr : program.procs[reader]? = some compactRead) :
    Meets w program proc ((privateSpec w).withCost fun input _ => privateCost input) := by
  have hbranches := writeBranches_meets (w := w) hb hc hr
  sep_enter ⟨xs, ds, oldLabels, oldParents, oldStarts⟩ with
    hlabels hparents hstarts hvalid hlo hhi hdir hstartsRoom hlabelsRoom hparentsRoom hfirstRoom hcap
  cases oldLabels with
  | nil => simp only [List.length_nil] at hlabels; omega
  | cons oldLabel restLabels =>
    cases oldParents with
    | nil => simp only [List.length_nil] at hparents; omega
    | cons oldParent restParents =>
      have hl : restLabels.length = total ds := by simp only [List.length_cons] at hlabels; omega
      have hp : restParents.length = total ds := by simp only [List.length_cons] at hparents; omega
      simp only [privateSpec, Spec.withCost, privateCost, Assn.list_cons]
      sep_step
      sep_step
      sep_step from (⟨xs, ds, restLabels, restParents, oldStarts⟩ : BranchInput)
      sep_run
      simp only [branchesCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      omega

def privateRootProgram : Program :=
  ⟨[writePrivate 1, writeBranches 1 2, copyMiddle 3, compactRead]⟩

theorem privateRootProgram_correct (w : Nat) :
    Meets w privateRootProgram 0 ((privateSpec w).withCost fun input _ => privateCost input) :=
  writePrivate_meets (branches := 1) (copier := 2) (reader := 3)
    (by simp [privateRootProgram]) (by simp [privateRootProgram])
    (by simp [privateRootProgram]) (by simp [privateRootProgram])

theorem privateRootProgram_deterministic : privateRootProgram.IsDeterministic := by
  simp [privateRootProgram, Program.IsDeterministic, writePrivate, writeBranches, copyMiddle, compactRead,
    forRange, forUp, Stmt.NoRand]

theorem privateCost_le_slot_size (input : BranchInput) :
    privateCost input ≤ 400 * (1 + input.intervals.length + total input.intervals) := by
  unfold privateCost
  omega

end BuyAtBulkTight.Execution.PhysicalForest
