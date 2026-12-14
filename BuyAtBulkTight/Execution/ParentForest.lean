import BuyAtBulkTight.Execution.ForestReplacement
import Mathlib.Data.List.Induction
import Mathlib.Data.List.GetD

/-!
# Forests represented by the physical parent array

Each array index is a physical vertex. Its stored parent is an earlier index or
itself at a root. Equal vertex labels are irrelevant to this graph. Appending a
middle copy attaches its first fresh index to an existing branch position and
every subsequent index to its predecessor, hence preserves acyclicity literally
for the stored parent values.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

def ParentValid (parents : List Nat) : Prop :=
  ∀ i < parents.length, parents.getD i 0 ≤ i

def parentGraph (parents : List Nat) : SimpleGraph Nat :=
  SimpleGraph.fromRel fun child parent => child < parents.length ∧ parents.getD child 0 = parent

@[simp] theorem parentGraph_nil : parentGraph [] = ⊥ := by
  ext a b
  simp [parentGraph, SimpleGraph.fromRel_adj]

theorem parentGraph_adj_lt {parents : List Nat} (hv : ParentValid parents) {a b : Nat}
    (hab : (parentGraph parents).Adj a b) : a < parents.length ∧ b < parents.length := by
  obtain ⟨_, ⟨ha, hget⟩ | ⟨hb, hget⟩⟩ := hab
  · have hp := hv a ha
    rw [hget] at hp
    omega
  · have hp := hv b hb
    rw [hget] at hp
    omega

theorem parentGraph_append (parents : List Nat) (parent : Nat) :
    parentGraph (parents ++ [parent]) = parentGraph parents ⊔ SimpleGraph.edge parents.length parent := by
  have hget (i : Nat) (hi : i < parents.length) :
      (parents ++ [parent]).getD i 0 = parents.getD i 0 :=
    List.getD_append _ _ _ _ hi
  have hlast : (parents ++ [parent]).getD parents.length 0 = parent := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp
  ext a b
  constructor
  · rintro ⟨hne, ⟨ha, hab⟩ | ⟨hb, hba⟩⟩
    · by_cases hsmall : a < parents.length
      · exact Or.inl ⟨hne, Or.inl ⟨hsmall, (hget a hsmall).symm.trans hab⟩⟩
      · have heq : a = parents.length := by simp only [List.length_append, List.length_singleton] at ha; omega
        subst a
        have hbp : b = parent := hab.symm.trans hlast
        exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, hbp⟩, hne⟩)
    · by_cases hsmall : b < parents.length
      · exact Or.inl ⟨hne, Or.inr ⟨hsmall, (hget b hsmall).symm.trans hba⟩⟩
      · have heq : b = parents.length := by simp only [List.length_append, List.length_singleton] at hb; omega
        subst b
        have hap : a = parent := hba.symm.trans hlast
        exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inr ⟨hap, rfl⟩, hne⟩)
  · intro hab
    rcases hab with ⟨hne, ⟨ha, hab⟩ | ⟨hb, hba⟩⟩ | hab
    · exact ⟨hne, Or.inl ⟨by simp only [List.length_append, List.length_singleton]; omega,
        (hget a ha).trans hab⟩⟩
    · exact ⟨hne, Or.inr ⟨by simp only [List.length_append, List.length_singleton]; omega,
        (hget b hb).trans hba⟩⟩
    · obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ := (SimpleGraph.edge_adj _ _ _ _).mp hab
      · exact ⟨hne, Or.inl ⟨by simp, hlast⟩⟩
      · exact ⟨hne, Or.inr ⟨by simp, hlast⟩⟩

theorem ParentValid.take_append {parents : List Nat} {parent : Nat}
    (hv : ParentValid (parents ++ [parent])) : ParentValid parents ∧ parent ≤ parents.length := by
  constructor
  · intro i hi
    have hh := hv i (by simp only [List.length_append, List.length_singleton]; omega)
    rwa [List.getD_append _ _ _ _ hi] at hh
  · have hh := hv parents.length (by simp)
    rw [List.getD_append_right _ _ _ _ (by omega)] at hh
    simpa using hh

theorem parentGraph_acyclic {parents : List Nat} (hv : ParentValid parents) :
    (parentGraph parents).IsAcyclic := by
  induction parents using List.reverseRecOn with
  | nil => simpa using SimpleGraph.isAcyclic_bot (V := Nat)
  | append_singleton parents parent ih =>
    obtain ⟨hbefore, hparent⟩ := hv.take_append
    rw [parentGraph_append]
    by_cases heq : parent = parents.length
    · simpa only [heq, SimpleGraph.edge_self_eq_bot, sup_bot_eq] using ih hbefore
    · apply (ih hbefore).sup_edge_of_not_reachable
      rintro ⟨walk⟩
      cases walk with
      | nil => exact heq rfl
      | cons edge tail =>
        have hh := parentGraph_adj_lt hbefore edge
        omega

def chainParents (first attachment count : Nat) : List Nat :=
  (List.range count).map fun i => if i = 0 then attachment else first + i - 1

@[simp] theorem chainParents_length (first attachment count : Nat) :
    (chainParents first attachment count).length = count := by simp [chainParents]

theorem chainParents_getElem (first attachment count : Nat) {i : Nat} (hi : i < count) :
    (chainParents first attachment count)[i]'(by simpa using hi) =
      if i = 0 then attachment else first + i - 1 := by simp [chainParents]

theorem chainParents_le {first attachment count i : Nat} (hattach : attachment ≤ first) (hi : i < count) :
    (chainParents first attachment count).getD i 0 ≤ first + i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), chainParents_getElem _ _ _ hi]
  split_ifs <;> omega

theorem ParentValid.append_chain {parents : List Nat} (hv : ParentValid parents)
    (attachment count : Nat) (hattach : attachment ≤ parents.length) :
    ParentValid (parents ++ chainParents parents.length attachment count) := by
  intro i hi
  by_cases hbefore : i < parents.length
  · rw [List.getD_append _ _ _ _ hbefore]
    exact hv i hbefore
  · have ht : i - parents.length < count := by
      simp only [List.length_append, chainParents_length] at hi
      omega
    rw [List.getD_append_right _ _ _ _ (by omega)]
    have hh := chainParents_le hattach ht
    omega

theorem copied_middle_preserves_forest {parents : List Nat} (hv : ParentValid parents)
    (attachment count : Nat) (hattach : attachment < parents.length) :
    (parentGraph (parents ++ chainParents parents.length attachment count)).IsAcyclic :=
  parentGraph_acyclic (hv.append_chain attachment count hattach.le)

end BuyAtBulkTight.Execution.PhysicalForest
