import BuyAtBulkTight.Execution.PrivateParentArrays
import BuyAtBulkTight.Execution.MiddleCopyMachine

/-!
# Executed construction of shared private prefix arrays

For each maximal prefix descriptor, the program copies one chain attached to the
existing private center root and saves that chain's first physical index. Later
requests use the saved start plus their prefix index. The source and descriptor
arrays remain unchanged. The loop invokes the actual singleton-interval copier,
so its cost is linear in copied vertices plus the number of stored slots.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

structure BranchInput where
  source : List Nat
  intervals : List Interval
  oldLabels : List Nat
  oldParents : List Nat
  oldStarts : List Nat

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

wram_def writeBranches (self copier : Nat)
    (source, sourceLength, lows, highs, directions, slots, labelsOut, parentsOut, startsOut, first, root) {
  if slots == 0 { return first }
  low := mem[lows]
  high := mem[highs]
  mem[startsOut] := first
  ignored := copier(source, sourceLength, lows, highs, directions, 1,
    high - low, labelsOut, parentsOut, first, root)
  finish := self(source, sourceLength, lows + 1, highs + 1, directions + 1, slots - 1,
    labelsOut + (high - low), parentsOut + (high - low), startsOut + 1, first + (high - low), root)
  return finish
}

def branchesSpec (w : Nat) : Spec BranchInput where
  pre := fun input args =>
    ⨆ (source : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (startsOut : Nat) (first : Nat) (root : Nat),
    ⌜args = [source, input.source.length, lo, hi, dir, input.intervals.length,
        labelsOut, parentsOut, startsOut, first, root] ∧
      input.oldLabels.length = total input.intervals ∧ input.oldParents.length = total input.intervals ∧
      input.oldStarts.length = input.intervals.length ∧
      (∀ d ∈ input.intervals, d.Valid input.source) ∧ root < first ∧
      lo + input.intervals.length < 2 ^ w ∧ hi + input.intervals.length < 2 ^ w ∧
      dir + input.intervals.length < 2 ^ w ∧ startsOut + input.intervals.length < 2 ^ w ∧
      labelsOut + total input.intervals < 2 ^ w ∧ parentsOut + total input.intervals < 2 ^ w ∧
      first + total input.intervals < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source input.source * Assn.list lo (lows input.intervals) *
      Assn.list hi (highs input.intervals) * Assn.list dir (directions input.intervals) *
      Assn.list labelsOut input.oldLabels * Assn.list parentsOut input.oldParents *
      Assn.list startsOut input.oldStarts
  post := fun input args value =>
    ⨆ (source : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (startsOut : Nat) (first : Nat) (root : Nat),
    ⌜args = [source, input.source.length, lo, hi, dir, input.intervals.length,
        labelsOut, parentsOut, startsOut, first, root] ∧ value = first + total input.intervals⌝ *
      Assn.list source input.source * Assn.list lo (lows input.intervals) *
      Assn.list hi (highs input.intervals) * Assn.list dir (directions input.intervals) *
      Assn.list labelsOut (expand input.source input.intervals) *
      Assn.list parentsOut (branchParents first root input.intervals) *
      Assn.list startsOut (branchStarts first input.intervals)

def branchesCost (input : BranchInput) : Nat :=
  400 * total input.intervals + 200 * input.intervals.length + 30

theorem writeBranches_meets {w : Nat} {program : Program} {self copier reader : Nat}
    (hp : program.procs[self]? = some (writeBranches self copier))
    (hc : program.procs[copier]? = some (copyMiddle reader))
    (hr : program.procs[reader]? = some compactRead) :
    Meets w program self ((branchesSpec w).withCost fun input _ => branchesCost input) := by
  have hcopy := copyMiddle_meets (w := w) hc hr
  refine meets_of_below (fun input _ => input.intervals.length) hp fun N hN => ?_
  sep_enter ⟨xs, ds, oldLabels, oldParents, oldStarts⟩ with
    hsmall hlabels hparents hstarts hvalid hroot hlo hhi hdir hstartsRoom hlabelsRoom hparentsRoom hfirstRoom hcap
  cases ds with
  | nil =>
    have hl : oldLabels = [] := by simpa using hlabels
    have hp : oldParents = [] := by simpa using hparents
    have hs : oldStarts = [] := by simpa using hstarts
    subst oldLabels
    subst oldParents
    subst oldStarts
    simp only [branchesSpec, Spec.withCost, Spec.below, branchesCost, branchParents, branchStarts,
      total_nil, expand_nil, lows, highs, directions, List.map_nil, List.length_nil, Assn.list_nil]
    sep_run
  | cons d ds =>
    have hd := hvalid d (by simp)
    have ht : ∀ e ∈ ds, e.Valid xs := fun e he => hvalid e (by simp [he])
    have hsingle : ∀ e ∈ [d], e.Valid xs := by simpa using hd
    have hcount : d.length = d.high - d.low := rfl
    have hfirstTotal : first + d.length + total ds < 2 ^ w := by
      simpa only [total_cons, Nat.add_assoc] using hfirstRoom
    have hls : d.length ≤ oldLabels.length := by simp only [total_cons] at hlabels; omega
    have hps : d.length ≤ oldParents.length := by simp only [total_cons] at hparents; omega
    cases oldStarts with
    | nil => simp at hstarts
    | cons oldStart restStarts =>
      have hrs : restStarts.length = ds.length := by simpa using hstarts
      have hlabelTake : (oldLabels.take d.length).length = d.length := by simp [Nat.min_eq_left hls]
      have hparentTake : (oldParents.take d.length).length = d.length := by simp [Nat.min_eq_left hps]
      have hlabelRest : (oldLabels.drop d.length).length = total ds := by simp; simp only [total_cons] at hlabels; omega
      have hparentRest : (oldParents.drop d.length).length = total ds := by simp; simp only [total_cons] at hparents; omega
      sep_apply split_list labelsOut hls
      sep_apply split_list parentsOut hps
      simp only [branchesSpec, Spec.withCost, Spec.below, branchesCost, branchParents, branchStarts,
        total_cons, expand_cons, lows, highs, directions, List.map_cons, List.length_cons,
        Assn.list_cons, Assn.list_append, view_length, chainParents_length, Nat.add_assoc]
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_apply (show Assn.list lo (lows [d]) = (lo ↦ d.low) from by simp [lows]).symm
      sep_apply (show Assn.list hi (highs [d]) = (hi ↦ d.high) from by simp [highs]).symm
      sep_apply (show Assn.list dir (directions [d]) = (dir ↦ if d.backward then 1 else 0) from by simp [directions]).symm
      sep_step from (⟨xs, [d], oldLabels.take d.length, oldParents.take d.length⟩ : MiddleInput)
      simp only [MiddleInput.labels, MiddleInput.count, total_cons, total_nil, Nat.add_zero,
        expand_cons, expand_nil, List.append_nil, lows, highs, directions, List.map_cons, List.map_nil,
        Assn.list_singleton]
      sep_step from (⟨xs, ds, oldLabels.drop d.length, oldParents.drop d.length, restStarts⟩ : BranchInput)
      sep_run
      all_goals simp only [middleCopyCost, MiddleInput.count, branchesCost, total_cons, total_nil,
        List.length_cons, List.length_nil, Nat.add_zero, Nat.mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      all_goals omega

def privateBranchesProgram : Program := ⟨[writeBranches 0 1, copyMiddle 2, compactRead]⟩

theorem privateBranchesProgram_correct (w : Nat) :
    Meets w privateBranchesProgram 0 ((branchesSpec w).withCost fun input _ => branchesCost input) :=
  writeBranches_meets (copier := 1) (reader := 2)
    (by simp [privateBranchesProgram]) (by simp [privateBranchesProgram]) (by simp [privateBranchesProgram])

theorem privateBranchesProgram_deterministic : privateBranchesProgram.IsDeterministic := by
  simp [privateBranchesProgram, Program.IsDeterministic, writeBranches, copyMiddle, compactRead,
    forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.PhysicalForest
