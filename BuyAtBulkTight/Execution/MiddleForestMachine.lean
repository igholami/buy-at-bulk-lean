import BuyAtBulkTight.Execution.MiddleForestArrays
import BuyAtBulkTight.Execution.IntervalSpanMachine

/-!
# Executed construction of every selected middle path and final edge

The caller reads each saved pair of private-prefix endpoints, calculates the span
from its actual interval array, copies that expansion, and records the final edge.
The output order preserves the selected identities in `MiddlePlan`. The cost keeps
both the number of descriptors and every copied vertex until specialized below.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

structure MiddleForestInput (E : Type) where
  source : List Nat
  plans : List (MiddlePlan E)
  oldLabels : List Nat
  oldParents : List Nat
  oldLeftEnds : List Nat
  oldRightEnds : List Nat

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

wram_def writeMiddles (self span copier : Nat)
    (source, sourceLength, slotCounts, lefts, rights, links, lows, highs, directions,
      labelsOut, parentsOut, leftEndsOut, rightEndsOut, first) {
  if links == 0 { return first }
  slots := mem[slotCounts]
  left := mem[lefts]
  right := mem[rights]
  count := span(lows, highs, slots)
  last := copier(source, sourceLength, lows, highs, directions, slots, count,
    labelsOut, parentsOut, first, left)
  mem[leftEndsOut] := last
  mem[rightEndsOut] := right
  finish := self(source, sourceLength, slotCounts + 1, lefts + 1, rights + 1, links - 1,
    lows + slots, highs + slots, directions + slots,
    labelsOut + count, parentsOut + count, leftEndsOut + 1, rightEndsOut + 1, first + count)
  return finish
}

def middleForestSpec (E : Type) (w : Nat) : Spec (MiddleForestInput E) where
  pre := fun input args =>
    ⨆ (source : Nat) (counts : Nat) (lefts : Nat) (rights : Nat)
      (lo : Nat) (hi : Nat) (dir : Nat) (labelsOut : Nat) (parentsOut : Nat)
      (leftEndsOut : Nat) (rightEndsOut : Nat) (first : Nat),
    ⌜args = [source, input.source.length, counts, lefts, rights, input.plans.length, lo, hi, dir,
        labelsOut, parentsOut, leftEndsOut, rightEndsOut, first] ∧
      input.oldLabels.length = middleVertexCount input.plans ∧
      input.oldParents.length = middleVertexCount input.plans ∧
      input.oldLeftEnds.length = input.plans.length ∧ input.oldRightEnds.length = input.plans.length ∧
      (∀ d ∈ middleSlots input.plans, d.Valid input.source) ∧
      (∀ p ∈ input.plans, p.Before first) ∧
      counts + input.plans.length < 2 ^ w ∧ lefts + input.plans.length < 2 ^ w ∧
      rights + input.plans.length < 2 ^ w ∧
      lo + (middleSlots input.plans).length < 2 ^ w ∧ hi + (middleSlots input.plans).length < 2 ^ w ∧
      dir + (middleSlots input.plans).length < 2 ^ w ∧
      leftEndsOut + input.plans.length < 2 ^ w ∧ rightEndsOut + input.plans.length < 2 ^ w ∧
      labelsOut + middleVertexCount input.plans < 2 ^ w ∧
      parentsOut + middleVertexCount input.plans < 2 ^ w ∧
      first + middleVertexCount input.plans < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source input.source * Assn.list counts (input.plans.map (fun p => p.intervals.length)) *
      Assn.list lefts (input.plans.map MiddlePlan.left) * Assn.list rights (input.plans.map MiddlePlan.right) *
      Assn.list lo (lows (middleSlots input.plans)) * Assn.list hi (highs (middleSlots input.plans)) *
      Assn.list dir (directions (middleSlots input.plans)) *
      Assn.list labelsOut input.oldLabels * Assn.list parentsOut input.oldParents *
      Assn.list leftEndsOut input.oldLeftEnds * Assn.list rightEndsOut input.oldRightEnds
  post := fun input args value =>
    ⨆ (source : Nat) (counts : Nat) (lefts : Nat) (rights : Nat)
      (lo : Nat) (hi : Nat) (dir : Nat) (labelsOut : Nat) (parentsOut : Nat)
      (leftEndsOut : Nat) (rightEndsOut : Nat) (first : Nat),
    ⌜args = [source, input.source.length, counts, lefts, rights, input.plans.length, lo, hi, dir,
        labelsOut, parentsOut, leftEndsOut, rightEndsOut, first] ∧ value = first + middleVertexCount input.plans⌝ *
      Assn.list source input.source * Assn.list counts (input.plans.map (fun p => p.intervals.length)) *
      Assn.list lefts (input.plans.map MiddlePlan.left) * Assn.list rights (input.plans.map MiddlePlan.right) *
      Assn.list lo (lows (middleSlots input.plans)) * Assn.list hi (highs (middleSlots input.plans)) *
      Assn.list dir (directions (middleSlots input.plans)) *
      Assn.list labelsOut (middleLabels input.source input.plans) *
      Assn.list parentsOut (middleParents first input.plans) *
      Assn.list leftEndsOut ((middleEnds first input.plans).map (fun e => e.2.1)) *
      Assn.list rightEndsOut ((middleEnds first input.plans).map (fun e => e.2.2))

def middlePlanCost {E : Type} (p : MiddlePlan E) : Nat :=
  total p.intervals * (80 * p.intervals.length + 110) + 50 * p.intervals.length + 250

def middleForestCost {E : Type} (plans : List (MiddlePlan E)) : Nat :=
  (plans.map middlePlanCost).sum + 100

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem writeMiddles_meets {E : Type} {w : Nat} {program : Program} {self span copier reader : Nat}
    (hp : program.procs[self]? = some (writeMiddles self span copier))
    (hs : program.procs[span]? = some (intervalSpan span))
    (hc : program.procs[copier]? = some (copyMiddle reader))
    (hr : program.procs[reader]? = some compactRead) :
    Meets w program self ((middleForestSpec E w).withCost fun input _ => middleForestCost input.plans) := by
  have hspan := intervalSpan_meets (w := w) hs
  have hcopy := copyMiddle_meets (w := w) hc hr
  refine meets_of_below (fun input _ => input.plans.length) hp fun N hN => ?_
  sep_enter ⟨xs, plans, oldLabels, oldParents, oldLeftEnds, oldRightEnds⟩ with
    hsmall hlabels hparents hleftLen hrightLen hvalid hbefore hcounts hlefts hrights hlo hhi hdir
      hleftRoom hrightRoom hlabelRoom hparentRoom hfirstRoom hcap
  cases plans with
  | nil =>
    have hl : oldLabels = [] := by simpa using hlabels
    have hp : oldParents = [] := by simpa using hparents
    have hle : oldLeftEnds = [] := by simpa using hleftLen
    have hre : oldRightEnds = [] := by simpa using hrightLen
    subst oldLabels
    subst oldParents
    subst oldLeftEnds
    subst oldRightEnds
    simp only [middleForestSpec, Spec.withCost, Spec.below, middleForestCost, middleSlots_nil,
      middleVertexCount_nil, middleLabels_nil, middleParents, middleEnds, lows, highs, directions,
      List.map_nil, List.length_nil, List.sum_nil, Assn.list_nil]
    sep_run
  | cons p ps =>
    have hvalidHere : ∀ d ∈ p.intervals, d.Valid xs := fun d hd => hvalid d (by simp [hd])
    have hvalidRest : ∀ d ∈ middleSlots ps, d.Valid xs := fun d hd => hvalid d (by simp [hd])
    have hordered : ∀ d ∈ p.intervals, d.low ≤ d.high := fun d hd => (hvalidHere d hd).1
    have hleft : p.left < first := (hbefore p (by simp)).1
    have hright : p.right < first := (hbefore p (by simp)).2
    have hbeforeRest : ∀ q ∈ ps, q.Before (first + total p.intervals) :=
      fun q hq => (hbefore q (by simp [hq])).mono (by omega)
    have hn : middleVertexCount (p :: ps) = total p.intervals + middleVertexCount ps := by simp
    have hslot : (middleSlots (p :: ps)).length = p.intervals.length + (middleSlots ps).length := by simp
    have hlt : total p.intervals ≤ oldLabels.length := by omega
    have hpt : total p.intervals ≤ oldParents.length := by omega
    cases oldLeftEnds with
    | nil => simp at hleftLen
    | cons oldLeft restLeft =>
      cases oldRightEnds with
      | nil => simp at hrightLen
      | cons oldRight restRight =>
        have hll : restLeft.length = ps.length := by simpa using hleftLen
        have hrr : restRight.length = ps.length := by simpa using hrightLen
        have hltake : (oldLabels.take (total p.intervals)).length = total p.intervals := by simp [Nat.min_eq_left hlt]
        have hptake : (oldParents.take (total p.intervals)).length = total p.intervals := by simp [Nat.min_eq_left hpt]
        have hlrest : (oldLabels.drop (total p.intervals)).length = middleVertexCount ps := by simp; omega
        have hprest : (oldParents.drop (total p.intervals)).length = middleVertexCount ps := by simp; omega
        sep_apply split_list labelsOut hlt
        sep_apply split_list parentsOut hpt
        simp only [middleForestSpec, Spec.withCost, Spec.below, middleForestCost,
          middleVertexCount_cons, middleSlots_cons, middleLabels_cons, middleParents, middleEnds,
          List.map_cons, List.map_append, List.length_cons, List.length_append, List.sum_cons,
          lows, highs, directions, Assn.list_append, Assn.list_cons, Assn.list_nil,
          List.length_nil, Nat.zero_add, Nat.add_zero, List.length_map, expand_length,
          middleParents_length, chainParents_length, Nat.add_assoc]
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step
        sep_step from p.intervals
        sep_step from (⟨xs, p.intervals, oldLabels.take (total p.intervals),
          oldParents.take (total p.intervals)⟩ : MiddleInput)
        simp only [MiddleInput.labels, MiddleInput.count]
        sep_step
        sep_step
        sep_step from (⟨xs, ps, oldLabels.drop (total p.intervals), oldParents.drop (total p.intervals),
          restLeft, restRight⟩ : MiddleForestInput E)
        sep_run
        all_goals try simp only [MiddleInput.count, MiddleInput.labels, middleLast] at *
        all_goals try simp only [middlePlanCost, middleForestCost, middleCopyCost, MiddleInput.count,
          middleLast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        all_goals try omega
        rw [hlast, mul_comm]
        apply Assn.mul_le_mul_of_le le_rfl
        apply Assn.credits_le_gc
        omega

def middleForestProgram : Program :=
  ⟨[writeMiddles 0 1 2, intervalSpan 1, copyMiddle 3, compactRead]⟩

theorem middleForestProgram_correct (E : Type) (w : Nat) :
    Meets w middleForestProgram 0
      ((middleForestSpec E w).withCost fun input _ => middleForestCost input.plans) :=
  writeMiddles_meets (span := 1) (copier := 2) (reader := 3)
    (by simp [middleForestProgram]) (by simp [middleForestProgram])
    (by simp [middleForestProgram]) (by simp [middleForestProgram])

theorem middleForestProgram_deterministic : middleForestProgram.IsDeterministic := by
  simp [middleForestProgram, Program.IsDeterministic, writeMiddles, intervalSpan, copyMiddle,
    compactRead, forRange, forUp, Stmt.NoRand]

theorem middleForestCost_le_three {E : Type} (plans : List (MiddlePlan E))
    (hpieces : ∀ p ∈ plans, p.intervals.length ≤ 3) :
    middleForestCost plans ≤ 350 * middleVertexCount plans + 400 * plans.length + 100 := by
  induction plans with
  | nil => simp [middleForestCost]
  | cons p ps ih =>
    have hp := hpieces p (by simp)
    have ht := ih (fun q hq => hpieces q (by simp [hq]))
    have hm := Nat.mul_le_mul_left (total p.intervals)
      (show 80 * p.intervals.length + 110 ≤ 350 by omega)
    simp only [middleForestCost, List.map_cons, List.sum_cons, middlePlanCost] at ht ⊢
    rw [middleVertexCount_cons]
    simp only [List.length_cons]
    omega

end BuyAtBulkTight.Execution.PhysicalForest
