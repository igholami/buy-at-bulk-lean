import BuyAtBulkTight.Execution.OrderedMassMachine
import Mathlib.Data.List.TakeDrop

/-!
# A first reached prefix is the literal quantile, including ties

This connects the searched cumulative mass index to the lower and strict lower
tails of the original record labels. Equal labels are all retained, regardless
of their order within the sorted block. Zero-mass records may be removed without
changing either mass inequality.
-/

namespace BuyAtBulkTight.Execution.ExactRational

variable {α L : Type*} [LinearOrder L]

def listMass (xs : List α) (weight : α → Nat) : Nat := (xs.map weight).sum

structure ListMassQuantile (xs : List α) (weight : α → Nat) (label : α → L)
    (target : Nat) (cutoff : L) : Prop where
  attained : ∃ x ∈ xs, label x = cutoff
  mass_ge : target ≤ listMass (xs.filter fun x => label x ≤ cutoff) weight
  mass_lt : listMass (xs.filter fun x => label x < cutoff) weight < target

theorem filter_mass_le (xs : List α) (weight : α → Nat) (predicate : α → Bool) :
    listMass (xs.filter predicate) weight ≤ listMass xs weight :=
  (List.filter_sublist.map weight).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem sorted_first_mass_quantile {xs : List α} (weight : α → Nat) (label : α → L)
    {target position : Nat} (hsorted : xs.Pairwise fun x y => label x ≤ label y)
    (hfirst : FirstMassIndex (xs.map weight) target position) :
    ListMassQuantile xs weight label target (label (xs[position]'(by simpa using hfirst.valid))) := by
  have hvalid : position < xs.length := by simpa using hfirst.valid
  let chosen := xs[position]
  let before := xs.take position
  let after := xs.drop (position + 1)
  have hsplit : before ++ chosen :: after = xs := by
    dsimp [before, chosen, after]
    rw [← List.drop_eq_getElem_cons hvalid, List.take_append_drop]
  have hsorted' : (before ++ chosen :: after).Pairwise (fun x y => label x ≤ label y) :=
    hsplit ▸ hsorted
  have hparts := List.pairwise_append.mp hsorted'
  have hbefore : ∀ x ∈ before, label x ≤ label chosen :=
    fun x hx => hparts.2.2 x hx chosen (by simp)
  have hafter : ∀ x ∈ after, label chosen ≤ label x := (List.pairwise_cons.mp hparts.2.1).1
  have hbeforeFilter : (before.filter fun x => label x ≤ label chosen) = before := by
    exact List.filter_eq_self.mpr (fun x hx => by simpa using hbefore x hx)
  have hafterFilter : ((chosen :: after).filter fun x => label x < label chosen) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · simpa using not_lt_of_ge (hafter x hx)
  have hbeforeMass : listMass before weight < target := by
    simpa only [listMass, before, List.map_take] using hfirst.before
  have hreached : target ≤ listMass before weight + weight chosen := by
    have hh := hfirst.reached
    rw [← List.map_take, List.take_add_one, List.getElem?_eq_getElem hvalid,
      Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hh
    exact hh
  refine ⟨⟨chosen, List.getElem_mem hvalid, rfl⟩, ?_, ?_⟩
  · have hh : target ≤ listMass
        ((before ++ chosen :: after).filter fun x => label x ≤ label chosen) weight := by
      rw [List.filter_append, hbeforeFilter]
      simp only [List.filter_cons, le_refl, decide_true, ite_true,
        listMass, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      exact hreached.trans (by dsimp [listMass]; omega)
    simpa only [hsplit] using hh
  · have hh : listMass
        ((before ++ chosen :: after).filter fun x => label x < label chosen) weight < target := by
      rw [List.filter_append, hafterFilter, List.append_nil]
      exact (filter_mass_le before weight _).trans_lt hbeforeMass
    simpa only [hsplit] using hh

theorem positive_filter_mass (xs : List α) (weight : α → Nat) (predicate : α → Bool) :
    listMass (xs.filter fun x => decide (0 < weight x) && predicate x) weight =
      listMass (xs.filter predicate) weight := by
  induction xs with
  | nil => simp [listMass]
  | cons x xs ih =>
    simp only [listMass] at ih ⊢
    by_cases hw : 0 < weight x <;> cases hp : predicate x <;>
      simp [hw, hp, ih, show ¬ 0 < weight x → weight x = 0 by omega]

def retainedRecordIDs (lengths masses : List Nat) (ids : List Nat) (cutoff : Nat) : List Nat :=
  ids.filter fun i => 0 < masses.getD i 0 ∧ lengths.getD i 0 ≤ cutoff

theorem retainedRecordIDs_mem {lengths masses ids : List Nat} {cutoff i : Nat} :
    i ∈ retainedRecordIDs lengths masses ids cutoff ↔
      i ∈ ids ∧ 0 < masses.getD i 0 ∧ lengths.getD i 0 ≤ cutoff := by
  simp [retainedRecordIDs]

theorem retainedRecordIDs_nodup (lengths masses ids : List Nat) (cutoff : Nat) (h : ids.Nodup) :
    (retainedRecordIDs lengths masses ids cutoff).Nodup := h.filter _

theorem retainedRecordIDs_mass (lengths masses ids : List Nat) (cutoff : Nat) :
    listMass (retainedRecordIDs lengths masses ids cutoff) (fun i => masses.getD i 0) =
      listMass (ids.filter fun i => lengths.getD i 0 ≤ cutoff) (fun i => masses.getD i 0) := by
  simpa only [retainedRecordIDs, Bool.decide_and] using
    positive_filter_mass ids (fun i => masses.getD i 0) (fun i => decide (lengths.getD i 0 ≤ cutoff))

end BuyAtBulkTight.Execution.ExactRational
