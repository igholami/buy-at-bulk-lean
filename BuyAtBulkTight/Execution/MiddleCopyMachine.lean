import BuyAtBulkTight.Execution.ParentForest
import BuyAtBulkTight.Execution.CompactReadMachine
import BuyAtBulkTight.External.WordRAM.Std.ListFacts

/-!
# Executed copying of a compact middle path into the physical forest

The program reads the supplied oriented intervals with the verified compact reader,
writes their exact expansion, and writes the actual parent array for fresh physical
indices. Its first parent is the already existing center-branch attachment; later
parents are the preceding fresh indices. The descriptor count remains in the bound;
the three-piece recipe theorem can then specialize it to a linear copy cost.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

structure MiddleInput where
  source : List Nat
  intervals : List Interval
  oldLabels : List Nat
  oldParents : List Nat

def MiddleInput.labels (input : MiddleInput) : List Nat := expand input.source input.intervals

def MiddleInput.count (input : MiddleInput) : Nat := total input.intervals

@[simp] theorem MiddleInput.labels_length (input : MiddleInput) : input.labels.length = input.count :=
  expand_length _ _

wram_def copyMiddle (reader : Nat)
    (source, sourceLength, lows, highs, directions, slots, count, labelsOut, parentsOut, first, attachment) {
  for i in 0 .. count {
    value := reader(source, sourceLength, lows, highs, directions, slots, i)
    mem[labelsOut + i] := value
    parent := attachment
    if i { parent := first + i - 1 }
    mem[parentsOut + i] := parent
    value := 0
    parent := 0
  }
  if count { return first + count - 1 }
  return attachment
}

def middleCopySpec (w : Nat) : Spec MiddleInput where
  pre := fun input args =>
    ⨆ (source : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (first : Nat) (attachment : Nat),
    ⌜args = [source, input.source.length, lo, hi, dir, input.intervals.length,
        input.count, labelsOut, parentsOut, first, attachment] ∧
      input.oldLabels.length = input.count ∧ input.oldParents.length = input.count ∧
      (∀ d ∈ input.intervals, d.Valid input.source) ∧ attachment < first ∧
      first + input.count < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source input.source * Assn.list lo (lows input.intervals) *
      Assn.list hi (highs input.intervals) * Assn.list dir (directions input.intervals) *
      Assn.list labelsOut input.oldLabels * Assn.list parentsOut input.oldParents
  post := fun input args value =>
    ⨆ (source : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (first : Nat) (attachment : Nat),
    ⌜args = [source, input.source.length, lo, hi, dir, input.intervals.length,
        input.count, labelsOut, parentsOut, first, attachment] ∧
      value = if input.count = 0 then attachment else first + input.count - 1⌝ *
      Assn.list source input.source * Assn.list lo (lows input.intervals) *
      Assn.list hi (highs input.intervals) * Assn.list dir (directions input.intervals) *
      Assn.list labelsOut input.labels * Assn.list parentsOut (chainParents first attachment input.count)

def middleCopyCost (input : MiddleInput) : Nat :=
  input.count * (80 * input.intervals.length + 110) + 50

theorem copyMiddle_meets {w : Nat} {program : Program} {proc reader : Nat}
    (hp : program.procs[proc]? = some (copyMiddle reader))
    (hr : program.procs[reader]? = some compactRead) :
    Meets w program proc ((middleCopySpec w).withCost fun input _ => middleCopyCost input) := by
  have hread := compactRead_meets (w := w) hr
  sep_enter input with hlabelLength hparentLength hvalid hattachment hroom hcap
  have hlabels := input.labels_length
  have hparents := chainParents_length first attachment input.count
  sep_for fun i => ⟨[source, input.source.length, lo, hi, dir, input.intervals.length,
      input.count, labelsOut, parentsOut, first, attachment, i, 0, 0],
    i ≤ input.count,
    (80 * input.intervals.length + 100) * (input.count - i) + 10,
    [Assn.list source input.source, Assn.list lo (lows input.intervals),
      Assn.list hi (highs input.intervals), Assn.list dir (directions input.intervals),
      Assn.list labelsOut (input.labels.take i ++ input.oldLabels.drop i),
      Assn.list parentsOut ((chainParents first attachment input.count).take i ++ input.oldParents.drop i)]⟩
  · have hiLabels : i < input.labels.length := by omega
    have hiParents : i < (chainParents first attachment input.count).length := by omega
    have hgetLabel : input.labels[i] = (expand input.source input.intervals).getD i 0 :=
      (List.getD_eq_getElem _ _ hiLabels).symm
    have hgetParent := chainParents_getElem first attachment input.count hhi
    have hsetLabel := WordRAM.Std.set_take_append_drop (Y := input.oldLabels)
      hiLabels (by omega) hgetLabel
    have hsetParent := WordRAM.Std.set_take_append_drop (Y := input.oldParents)
      hiParents (by omega) hgetParent
    have hlabelArray : (input.labels.take i ++ input.oldLabels.drop i).length = input.count := by
      simp only [List.length_append, List.length_take, List.length_drop, hlabels, hlabelLength]
      omega
    have hparentArray : ((chainParents first attachment input.count).take i ++ input.oldParents.drop i).length =
        input.count := by
      simp only [List.length_append, List.length_take, List.length_drop, hparents, hparentLength]
      omega
    sep_run
    all_goals simp_all only [hsetLabel, hsetParent, ite_true, ite_false]
  · sep_run
    all_goals try exact WordRAM.Std.take_append_drop_eq (by omega) (by omega)
    all_goals omega
  · norm_num [middleCopyCost, Nat.cast_add, Nat.cast_mul]
    <;> ring_nf
    <;> omega

def middleCopyProgram : Program := ⟨[copyMiddle 1, compactRead]⟩

theorem middleCopyProgram_correct (w : Nat) :
    Meets w middleCopyProgram 0 ((middleCopySpec w).withCost fun input _ => middleCopyCost input) :=
  copyMiddle_meets (reader := 1) (by simp [middleCopyProgram]) (by simp [middleCopyProgram])

theorem middleCopyProgram_deterministic : middleCopyProgram.IsDeterministic := by
  simp [middleCopyProgram, Program.IsDeterministic, copyMiddle, compactRead, forRange, forUp, Stmt.NoRand]

theorem middleCopyCost_le_three (input : MiddleInput) (hpieces : input.intervals.length ≤ 3) :
    middleCopyCost input ≤ 350 * input.count + 50 := by
  unfold middleCopyCost
  have hh := Nat.mul_le_mul_left input.count (show 80 * input.intervals.length + 110 ≤ 350 by omega)
  omega

end BuyAtBulkTight.Execution.PhysicalForest
