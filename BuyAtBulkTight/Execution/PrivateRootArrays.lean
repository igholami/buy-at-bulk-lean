import BuyAtBulkTight.Execution.PrivateParentArrays

/-!
# Adding a private center component to the physical arrays

The new center root stores its own physical index as parent. Every maximal prefix
chain then attaches to that root. Both the forest invariant and its center-owner
annotation are derived from these exact words, and previously allocated indices
retain their owners.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals

variable {C : Type}

def rootOwner (owner : Nat → C) (first : Nat) (center : C) : Nat → C :=
  fun v => if v < first then owner v else center

theorem ParentValid.append_root {parents : List Nat} (hv : ParentValid parents) :
    ParentValid (parents ++ [parents.length]) := by
  simpa [chainParents] using hv.append_chain parents.length 1 le_rfl

theorem ParentOwned.append_root {parents : List Nat} {owner : Nat → C}
    (hv : ParentValid parents) (ho : ParentOwned parents owner) (center : C) :
    ParentOwned (parents ++ [parents.length]) (rootOwner owner parents.length center) := by
  intro i hi
  by_cases hb : i < parents.length
  · rw [List.getD_append _ _ _ _ hb]
    have hp : parents.getD i 0 < parents.length := (hv i hb).trans_lt hb
    simpa only [rootOwner, if_pos hb, if_pos hp] using ho i hb
  · have he : i = parents.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp

def OwnedParents.addRoot (forest : OwnedParents C) (center : C) : OwnedParents C where
  parents := forest.parents ++ [forest.parents.length]
  owner := rootOwner forest.owner forest.parents.length center
  valid := forest.valid.append_root
  owned := forest.owned.append_root forest.valid center

@[simp] theorem OwnedParents.addRoot_length (forest : OwnedParents C) (center : C) :
    (forest.addRoot center).parents.length = forest.parents.length + 1 := by simp [OwnedParents.addRoot]

theorem OwnedParents.addRoot_owner_old (forest : OwnedParents C) (center : C)
    {v : Nat} (hv : v < forest.parents.length) :
    (forest.addRoot center).owner v = forest.owner v := by simp [OwnedParents.addRoot, rootOwner, hv]

theorem OwnedParents.addRoot_owner_new (forest : OwnedParents C) (center : C)
    {v : Nat} (hv : forest.parents.length ≤ v) :
    (forest.addRoot center).owner v = center := by
  simp [OwnedParents.addRoot, rootOwner, Nat.not_lt.mpr hv]

def OwnedParents.addPrivate (forest : OwnedParents C) (center : C) (ds : List Interval) : OwnedParents C :=
  (forest.addRoot center).appendBranches forest.parents.length (by simp) ds

theorem OwnedParents.addPrivate_parents (forest : OwnedParents C) (center : C) (ds : List Interval) :
    (forest.addPrivate center ds).parents =
      forest.parents ++ [forest.parents.length] ++ branchParents (forest.parents.length + 1) forest.parents.length ds := by
  rw [OwnedParents.addPrivate, OwnedParents.appendBranches_parents]
  simp [OwnedParents.addRoot]

@[simp] theorem OwnedParents.addPrivate_length (forest : OwnedParents C) (center : C) (ds : List Interval) :
    (forest.addPrivate center ds).parents.length = forest.parents.length + 1 + total ds := by
  rw [forest.addPrivate_parents center ds]
  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem OwnedParents.addPrivate_owner_old (forest : OwnedParents C) (center : C) (ds : List Interval)
    {v : Nat} (hv : v < forest.parents.length) :
    (forest.addPrivate center ds).owner v = forest.owner v := by
  rw [OwnedParents.addPrivate, OwnedParents.appendBranches_owner_old _ _ _ _ (by simp; omega),
    forest.addRoot_owner_old center hv]

theorem OwnedParents.addPrivate_owner_new (forest : OwnedParents C) (center : C) (ds : List Interval)
    {v : Nat} (hv : forest.parents.length ≤ v) :
    (forest.addPrivate center ds).owner v = center := by
  cases ds with
  | nil => exact forest.addRoot_owner_new center hv
  | cons d ds =>
    by_cases hi : v < (forest.addRoot center).parents.length
    · rw [OwnedParents.addPrivate, OwnedParents.appendBranches_owner_old _ _ _ _ hi,
        forest.addRoot_owner_new center hv]
    · rw [OwnedParents.addPrivate, OwnedParents.appendBranches_owner_new _ _ _ _ (by simp) (by omega),
        forest.addRoot_owner_new center le_rfl]

end BuyAtBulkTight.Execution.PhysicalForest
