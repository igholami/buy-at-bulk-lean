import BuyAtBulkTight.Execution.ParentForest

/-!
# Center provenance through the actual physical parent array

Ownership is a proof annotation, not an additional runtime oracle. A fresh middle
chain inherits its existing attachment's center. The stored parent array itself
still determines the physical edges. Appending a chain preserves all previous
owners and makes every new parent edge stay inside the assigned center.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

variable {C : Type}

def ParentOwned (parents : List Nat) (owner : Nat → C) : Prop :=
  ∀ i < parents.length, owner (parents.getD i 0) = owner i

theorem ParentOwned.adj {parents : List Nat} {owner : Nat → C} (howner : ParentOwned parents owner)
    {a b : Nat} (hab : (parentGraph parents).Adj a b) : owner a = owner b := by
  obtain ⟨_, ⟨ha, hget⟩ | ⟨hb, hget⟩⟩ := hab
  · have hh := howner a ha
    rw [hget] at hh
    exact hh.symm
  · have hh := howner b hb
    rwa [hget] at hh

def appendOwner (owner : Nat → C) (first attachment : Nat) : Nat → C :=
  fun v => if v < first then owner v else owner attachment

@[simp] theorem appendOwner_old (owner : Nat → C) {first attachment v : Nat} (hv : v < first) :
    appendOwner owner first attachment v = owner v := by simp [appendOwner, hv]

@[simp] theorem appendOwner_fresh (owner : Nat → C) {first attachment v : Nat} (hv : first ≤ v) :
    appendOwner owner first attachment v = owner attachment := by simp [appendOwner, Nat.not_lt.mpr hv]

theorem ParentOwned.append_chain {parents : List Nat} {owner : Nat → C}
    (hv : ParentValid parents) (ho : ParentOwned parents owner)
    (attachment count : Nat) (hattach : attachment < parents.length) :
    ParentOwned (parents ++ chainParents parents.length attachment count)
      (appendOwner owner parents.length attachment) := by
  intro i hi
  by_cases hbefore : i < parents.length
  · rw [List.getD_append _ _ _ _ hbefore]
    have hp : parents.getD i 0 < parents.length := (hv i hbefore).trans_lt hbefore
    rw [appendOwner_old _ hp, appendOwner_old _ hbefore]
    exact ho i hbefore
  · have ht : i - parents.length < count := by
      simp only [List.length_append, chainParents_length] at hi
      omega
    rw [List.getD_append_right _ _ _ _ (by omega),
      List.getD_eq_getElem _ _ (by simpa using ht), chainParents_getElem _ _ _ ht]
    split_ifs with hz
    · rw [appendOwner_old _ hattach, appendOwner_fresh _ (by omega)]
    · rw [appendOwner_fresh _ (by omega), appendOwner_fresh _ (by omega)]

structure OwnedParents (C : Type) where
  parents : List Nat
  owner : Nat → C
  valid : ParentValid parents
  owned : ParentOwned parents owner

def OwnedParents.append (forest : OwnedParents C) (attachment count : Nat)
    (ha : attachment < forest.parents.length) : OwnedParents C where
  parents := forest.parents ++ chainParents forest.parents.length attachment count
  owner := appendOwner forest.owner forest.parents.length attachment
  valid := forest.valid.append_chain attachment count ha.le
  owned := forest.owned.append_chain forest.valid attachment count ha

theorem OwnedParents.acyclic (forest : OwnedParents C) : (parentGraph forest.parents).IsAcyclic :=
  parentGraph_acyclic forest.valid

@[simp] theorem OwnedParents.append_length (forest : OwnedParents C) (attachment count : Nat)
    (ha : attachment < forest.parents.length) :
    (forest.append attachment count ha).parents.length = forest.parents.length + count := by
  simp [OwnedParents.append]

theorem OwnedParents.append_owner_old (forest : OwnedParents C) (attachment count : Nat)
    (ha : attachment < forest.parents.length) {v : Nat} (hv : v < forest.parents.length) :
    (forest.append attachment count ha).owner v = forest.owner v :=
  appendOwner_old _ hv

theorem OwnedParents.append_owner_new (forest : OwnedParents C) (attachment count : Nat)
    (ha : attachment < forest.parents.length) {v : Nat} (hv : forest.parents.length ≤ v) :
    (forest.append attachment count ha).owner v = forest.owner attachment :=
  appendOwner_fresh _ hv

theorem OwnedParents.append_last_owner (forest : OwnedParents C) (attachment count : Nat)
    (ha : attachment < forest.parents.length) :
    (forest.append attachment count ha).owner
        (if count = 0 then attachment else forest.parents.length + count - 1) = forest.owner attachment := by
  split_ifs with hz
  · exact forest.append_owner_old attachment count ha ha
  · exact forest.append_owner_new attachment count ha (by omega)

end BuyAtBulkTight.Execution.PhysicalForest
