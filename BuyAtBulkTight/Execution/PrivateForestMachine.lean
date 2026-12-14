import BuyAtBulkTight.Execution.PrivateForestArrays
import BuyAtBulkTight.Execution.PrivateRootMachine

/-!
# Executed global construction of every shared private center tree

The caller advances its output addresses using the end index returned by the
actual private-root procedure. It advances descriptor addresses by the stored
slot count and saves each root index. The specification gives all four resulting
arrays, and the total cost is linear in the aggregate vertices and prefix slots.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

structure ForestInput (C : Type) where
  source : List Nat
  plans : List (CenterPlan C)
  oldLabels : List Nat
  oldParents : List Nat
  oldStarts : List Nat
  oldRoots : List Nat

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

wram_def writeForest (self builder : Nat)
    (source, sourceLength, centerLabels, slotCounts, centers, lows, highs, directions,
      labelsOut, parentsOut, startsOut, rootsOut, first) {
  if centers == 0 { return first }
  label := mem[centerLabels]
  slots := mem[slotCounts]
  mem[rootsOut] := first
  next := builder(source, sourceLength, lows, highs, directions, slots,
    labelsOut, parentsOut, startsOut, first, label)
  finish := self(source, sourceLength, centerLabels + 1, slotCounts + 1, centers - 1,
    lows + slots, highs + slots, directions + slots,
    labelsOut + (next - first), parentsOut + (next - first), startsOut + slots, rootsOut + 1, next)
  return finish
}

def forestSpec (C : Type) (w : Nat) : Spec (ForestInput C) where
  pre := fun input args =>
    ⨆ (source : Nat) (centers : Nat) (counts : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (startsOut : Nat) (rootsOut : Nat) (first : Nat),
    ⌜args = [source, input.source.length, centers, counts, input.plans.length, lo, hi, dir,
        labelsOut, parentsOut, startsOut, rootsOut, first] ∧
      input.oldLabels.length = privateVertexCount input.plans ∧
      input.oldParents.length = privateVertexCount input.plans ∧
      input.oldStarts.length = (forestSlots input.plans).length ∧ input.oldRoots.length = input.plans.length ∧
      (∀ d ∈ forestSlots input.plans, d.Valid input.source) ∧
      centers + input.plans.length < 2 ^ w ∧ counts + input.plans.length < 2 ^ w ∧
      lo + (forestSlots input.plans).length < 2 ^ w ∧ hi + (forestSlots input.plans).length < 2 ^ w ∧
      dir + (forestSlots input.plans).length < 2 ^ w ∧ startsOut + (forestSlots input.plans).length < 2 ^ w ∧
      rootsOut + input.plans.length < 2 ^ w ∧
      labelsOut + privateVertexCount input.plans < 2 ^ w ∧
      parentsOut + privateVertexCount input.plans < 2 ^ w ∧
      first + privateVertexCount input.plans < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source input.source * Assn.list centers (input.plans.map CenterPlan.label) *
      Assn.list counts (input.plans.map (fun p => p.branches.length)) *
      Assn.list lo (lows (forestSlots input.plans)) * Assn.list hi (highs (forestSlots input.plans)) *
      Assn.list dir (directions (forestSlots input.plans)) *
      Assn.list labelsOut input.oldLabels * Assn.list parentsOut input.oldParents *
      Assn.list startsOut input.oldStarts * Assn.list rootsOut input.oldRoots
  post := fun input args value =>
    ⨆ (source : Nat) (centers : Nat) (counts : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (startsOut : Nat) (rootsOut : Nat) (first : Nat),
    ⌜args = [source, input.source.length, centers, counts, input.plans.length, lo, hi, dir,
        labelsOut, parentsOut, startsOut, rootsOut, first] ∧ value = first + privateVertexCount input.plans⌝ *
      Assn.list source input.source * Assn.list centers (input.plans.map CenterPlan.label) *
      Assn.list counts (input.plans.map (fun p => p.branches.length)) *
      Assn.list lo (lows (forestSlots input.plans)) * Assn.list hi (highs (forestSlots input.plans)) *
      Assn.list dir (directions (forestSlots input.plans)) *
      Assn.list labelsOut (forestLabels input.source input.plans) *
      Assn.list parentsOut (forestParents first input.plans) *
      Assn.list startsOut (forestStarts first input.plans) * Assn.list rootsOut (forestRoots first input.plans)

def forestCost {C : Type} (input : ForestInput C) : Nat :=
  400 * total (forestSlots input.plans) + 200 * (forestSlots input.plans).length + 300 * input.plans.length + 100

set_option maxHeartbeats 1000000 in
theorem writeForest_meets {C : Type} {w : Nat} {program : Program} {self builder branches copier reader : Nat}
    (hp : program.procs[self]? = some (writeForest self builder))
    (hb : program.procs[builder]? = some (writePrivate branches))
    (hbr : program.procs[branches]? = some (writeBranches branches copier))
    (hc : program.procs[copier]? = some (copyMiddle reader))
    (hr : program.procs[reader]? = some compactRead) :
    Meets w program self ((forestSpec C w).withCost fun input _ => forestCost input) := by
  have hprivate := writePrivate_meets (w := w) hb hbr hc hr
  refine meets_of_below (fun input _ => input.plans.length) hp fun N hN => ?_
  sep_enter ⟨xs, plans, oldLabels, oldParents, oldStarts, oldRoots⟩ with
    hsmall hlabels hparents hstarts hroots hvalid hcenters hcounts hlo hhi hdir hstartsRoom hrootsRoom
      hlabelsRoom hparentsRoom hfirstRoom hcap
  cases plans with
  | nil =>
    have hl : oldLabels = [] := by simpa using hlabels
    have hp : oldParents = [] := by simpa using hparents
    have hs : oldStarts = [] := by simpa using hstarts
    have hr : oldRoots = [] := by simpa using hroots
    subst oldLabels
    subst oldParents
    subst oldStarts
    subst oldRoots
    simp only [forestSpec, Spec.withCost, Spec.below, forestCost, forestSlots_nil,
      privateVertexCount_nil, forestLabels, forestParents, forestStarts, forestRoots,
      total_nil, lows, highs, directions, List.map_nil, List.flatMap_nil, List.length_nil, Assn.list_nil]
    sep_run
  | cons p ps =>
    have hvalidHere : ∀ d ∈ p.branches, d.Valid xs := fun d hd => hvalid d (by simp [hd])
    have hvalidRest : ∀ d ∈ forestSlots ps, d.Valid xs := fun d hd => hvalid d (by simp [hd])
    have hn : privateVertexCount (p :: ps) = 1 + total p.branches + privateVertexCount ps := rfl
    have hslot : (forestSlots (p :: ps)).length = p.branches.length + (forestSlots ps).length := by simp
    have hlt : 1 + total p.branches ≤ oldLabels.length := by omega
    have hpt : 1 + total p.branches ≤ oldParents.length := by omega
    have hst : p.branches.length ≤ oldStarts.length := by omega
    cases oldRoots with
    | nil => simp at hroots
    | cons oldRoot restRoots =>
      have hrr : restRoots.length = ps.length := by simpa using hroots
      have hlTake : (oldLabels.take (1 + total p.branches)).length = 1 + total p.branches := by simp [Nat.min_eq_left hlt]
      have hpTake : (oldParents.take (1 + total p.branches)).length = 1 + total p.branches := by simp [Nat.min_eq_left hpt]
      have hsTake : (oldStarts.take p.branches.length).length = p.branches.length := by simp [Nat.min_eq_left hst]
      have hlRest : (oldLabels.drop (1 + total p.branches)).length = privateVertexCount ps := by simp; omega
      have hpRest : (oldParents.drop (1 + total p.branches)).length = privateVertexCount ps := by simp; omega
      have hsRest : (oldStarts.drop p.branches.length).length = (forestSlots ps).length := by simp; omega
      sep_apply split_list labelsOut hlt
      sep_apply split_list parentsOut hpt
      sep_apply split_list startsOut hst
      simp only [forestSpec, Spec.withCost, Spec.below, forestCost, forestSlots_cons,
        privateVertexCount_cons, forestLabels, forestParents, forestStarts, forestRoots,
        List.flatMap_cons, List.map_cons, List.map_append, List.length_cons, List.length_append,
        lows, highs, directions, Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_nil,
        Nat.add_zero, Nat.zero_add, List.length_map,
        expand_length, branchParents_length, branchStarts_length, Nat.add_assoc]
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step from (⟨xs, p.branches, oldLabels.take (1 + total p.branches),
        oldParents.take (1 + total p.branches), oldStarts.take p.branches.length⟩ : BranchInput)
      sep_apply Assn.list_cons labelsOut p.label (expand xs p.branches)
      sep_apply Assn.list_cons parentsOut first (branchParents (first + 1) first p.branches)
      sep_step from (⟨xs, ps, oldLabels.drop (1 + total p.branches),
        oldParents.drop (1 + total p.branches), oldStarts.drop p.branches.length, restRoots⟩ : ForestInput C)
      sep_run
      all_goals try simp only [privateCost, forestCost, forestSlots_cons, total_append_eq,
        List.length_append, List.length_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      all_goals omega

def privateForestProgram : Program :=
  ⟨[writeForest 0 1, writePrivate 2, writeBranches 2 3, copyMiddle 4, compactRead]⟩

theorem privateForestProgram_correct (C : Type) (w : Nat) :
    Meets w privateForestProgram 0 ((forestSpec C w).withCost fun input _ => forestCost input) :=
  writeForest_meets (builder := 1) (branches := 2) (copier := 3) (reader := 4)
    (by simp [privateForestProgram]) (by simp [privateForestProgram])
    (by simp [privateForestProgram]) (by simp [privateForestProgram]) (by simp [privateForestProgram])

theorem privateForestProgram_deterministic : privateForestProgram.IsDeterministic := by
  simp [privateForestProgram, Program.IsDeterministic, writeForest, writePrivate, writeBranches, copyMiddle,
    compactRead, forRange, forUp, Stmt.NoRand]

theorem forestCost_le_slot_size {C : Type} (input : ForestInput C) :
    forestCost input ≤ 400 * (input.plans.length + (forestSlots input.plans).length +
      total (forestSlots input.plans)) + 100 := by
  unfold forestCost
  omega

end BuyAtBulkTight.Execution.PhysicalForest
