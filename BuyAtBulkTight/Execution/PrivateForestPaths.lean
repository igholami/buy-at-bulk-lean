import BuyAtBulkTight.Execution.PhysicalPrefixPaths
import BuyAtBulkTight.Execution.PrivateForestArrays

/-!
# Saved prefix paths in the complete global private forest

The chain positions below are derived from the constructor's literal global parent
array, including all earlier and later center components. The label calculation
reads the same copied branch arrays and returns the requested initial interval.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open SimpleGraph BuyAtBulkTight.Execution.CompactIntervals

theorem ParentValid.append_forest {C : Type} {parents : List Nat} (hvalid : ParentValid parents)
    (plans : List (CenterPlan C)) : ParentValid (parents ++ forestParents parents.length plans) := by
  induction plans generalizing parents with
  | nil => simpa [forestParents] using hvalid
  | cons p ps ih =>
    have hroot := hvalid.append_root
    have hbranches := hroot.append_branches parents.length (by simp) p.branches
    have hh := ih hbranches
    simpa only [forestParents, List.length_append, List.length_singleton, branchParents_length,
      List.append_assoc, Nat.add_assoc] using hh

theorem forestParents_valid {C : Type} (plans : List (CenterPlan C)) :
    ParentValid (forestParents 0 plans) := by
  have hnil : ParentValid [] := by intro i hi; simp at hi
  simpa using hnil.append_forest plans

theorem forestParents_acyclic {C : Type} (plans : List (CenterPlan C)) :
    (parentGraph (forestParents 0 plans)).IsAcyclic :=
  parentGraph_acyclic (forestParents_valid plans)

theorem privateForest_chainAt {C : Type} (before : List Nat) {plans : List (CenterPlan C)}
    {i j : Nat} (hi : i < plans.length) (hj : j < plans[i].branches.length) :
    ChainAt (before ++ forestParents before.length plans)
      (before.length + privateVertexCount (plans.take i))
      (before.length + privateVertexCount (plans.take i) + 1 + total (plans[i].branches.take j))
      plans[i].branches[j].length := by
  induction plans generalizing before i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      have hj' : j < p.branches.length := hj
      have hh := branch_chainAt (before ++ [before.length]) before.length (by simp) hj'
      simp only [List.length_append, List.length_singleton] at hh
      rw [branchStarts_getElem _ hj'] at hh
      have he := hh.extend (forestParents (before.length + 1 + total p.branches) ps)
      simpa only [forestParents, List.take_zero, privateVertexCount_nil, Nat.add_zero,
        List.getElem_cons_zero, List.append_assoc] using he
    | succ i =>
      let next := before ++ [before.length] ++ branchParents (before.length + 1) before.length p.branches
      have hh := ih next (i := i) (by simpa using hi) (by simpa using hj)
      simpa only [next, forestParents, List.take_succ_cons, privateVertexCount_cons,
        List.getElem_cons_succ, List.length_append, List.length_singleton, branchParents_length,
        List.append_assoc, Nat.add_assoc] using hh

theorem branch_range_labels (before source : List Nat) {ds : List Interval} {index amount : Nat}
    (hi : index < ds.length) (ha : amount ≤ ds[index].length) :
    (List.range' ((branchStarts before.length ds).getD index 0) amount).map
        (fun v => (before ++ expand source ds).getD v 0) =
      (view source ds[index]).take amount := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left ha]
  · intro i hleft hright
    have hiAmount : i < amount := by simpa using hleft
    simp only [List.getElem_map, List.getElem_range', List.getElem_take]
    have hh := branchEndpoint_label before source hi (amount := i + 1) (by omega) (by omega)
    have he : branchEndpoint before.length ds index (i + 1) =
        (branchStarts before.length ds).getD index 0 + i := by
      unfold branchEndpoint
      omega
    rw [he, Nat.add_sub_cancel,
      List.getD_eq_getElem (view source ds[index]) 0 (by simpa using (show i < ds[index].length by omega))] at hh
    simpa only [Nat.one_mul] using hh

theorem branch_range_labels_extend (before source after : List Nat) {ds : List Interval} {index amount : Nat}
    (hi : index < ds.length) (ha : amount ≤ ds[index].length) :
    (List.range' ((branchStarts before.length ds).getD index 0) amount).map
        (fun v => (before ++ expand source ds ++ after).getD v 0) =
      (view source ds[index]).take amount := by
  rw [← branch_range_labels before source hi ha]
  apply List.map_congr_left
  intro v hv
  have hr := List.mem_range'.mp hv
  have hs := branchEndpoint_sum_le before.length hi ha
  apply List.getD_append
  simp only [List.length_append, expand_length]
  omega

set_option backward.isDefEq.respectTransparency false in
/-- This graph path is the saved prefix itself even when the array retains the
entire longer source path and later allocations. Its labels contain no tail. -/
theorem branch_path_labels {beforeParents beforeLabels source afterParents afterLabels : List Nat}
    (hlen : beforeLabels.length = beforeParents.length) {root : Nat} (hr : root < beforeParents.length)
    {ds : List Interval} {index amount : Nat} (hi : index < ds.length)
    (hpos : 0 < amount) (ha : amount ≤ ds[index].length)
    {H : SimpleGraph Nat} (hforest : H.IsAcyclic)
    (hle : parentGraph (beforeParents ++ branchParents beforeParents.length root ds ++ afterParents) ≤ H)
    (path : H.Path root (branchEndpoint beforeParents.length ds index amount)) :
    path.val.support.map (fun v => (beforeLabels ++ expand source ds ++ afterLabels).getD v 0) =
      beforeLabels.getD root 0 :: (view source ds[index]).take amount := by
  have hc := (branch_chainAt beforeParents root hr hi).extend afterParents
  have hget := List.getD_eq_getElem (branchStarts beforeParents.length ds) 0 (by simpa using hi)
  have hp := hc.prefixPath_unique amount hpos ha hforest hle
  rw [← hget] at hp
  have he := hp path
  rw [he, List.map_cons]
  have hroot : (beforeLabels ++ expand source ds ++ afterLabels).getD root 0 = beforeLabels.getD root 0 := by
    rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  rw [hroot, ← hlen]
  congr 1
  exact branch_range_labels_extend beforeLabels source afterLabels hi ha

end BuyAtBulkTight.Execution.PhysicalForest
