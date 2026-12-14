import BuyAtBulkTight.Execution.PrivateRootArrays

/-!
# Global arrays for all private center components

Every center plan contributes its root and one maximal chain per prefix slot.
The recursive definitions advance by the exact number of written vertices and
slots. They will be the postcondition of the global constructor, including its
root and branch-start arrays. Center ownership is proved for every allocated
component interval and is retained after later components are appended.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals

structure CenterPlan (C : Type) where
  center : C
  label : Nat
  branches : List Interval

variable {C : Type}

def forestSlots (plans : List (CenterPlan C)) : List Interval := plans.flatMap CenterPlan.branches

def privateVertexCount (plans : List (CenterPlan C)) : Nat :=
  (plans.map (fun p => 1 + total p.branches)).sum

def forestLabels (source : List Nat) (plans : List (CenterPlan C)) : List Nat :=
  plans.flatMap fun p => p.label :: expand source p.branches

def forestParents (first : Nat) : List (CenterPlan C) → List Nat
  | [] => []
  | p :: ps => [first] ++ branchParents (first + 1) first p.branches ++
      forestParents (first + 1 + total p.branches) ps

def forestStarts (first : Nat) : List (CenterPlan C) → List Nat
  | [] => []
  | p :: ps => branchStarts (first + 1) p.branches ++
      forestStarts (first + 1 + total p.branches) ps

def forestRoots (first : Nat) : List (CenterPlan C) → List Nat
  | [] => []
  | p :: ps => first :: forestRoots (first + 1 + total p.branches) ps

@[simp] theorem privateVertexCount_nil : privateVertexCount ([] : List (CenterPlan C)) = 0 := rfl

@[simp] theorem privateVertexCount_cons (p : CenterPlan C) (ps : List (CenterPlan C)) :
    privateVertexCount (p :: ps) = 1 + total p.branches + privateVertexCount ps := rfl

@[simp] theorem forestSlots_nil : forestSlots ([] : List (CenterPlan C)) = [] := rfl

@[simp] theorem forestSlots_cons (p : CenterPlan C) (ps : List (CenterPlan C)) :
    forestSlots (p :: ps) = p.branches ++ forestSlots ps := rfl

theorem total_append_eq (ds es : List Interval) : total (ds ++ es) = total ds + total es := by
  simp [total]

theorem privateVertexCount_eq (plans : List (CenterPlan C)) :
    privateVertexCount plans = plans.length + total (forestSlots plans) := by
  induction plans with
  | nil => rfl
  | cons p ps ih =>
    rw [privateVertexCount_cons, forestSlots_cons, total_append_eq, ih]
    simp only [List.length_cons]
    omega

@[simp] theorem forestLabels_length (source : List Nat) (plans : List (CenterPlan C)) :
    (forestLabels source plans).length = privateVertexCount plans := by
  induction plans with
  | nil => rfl
  | cons p ps ih =>
    simp only [forestLabels, List.flatMap_cons, List.length_append, List.length_cons, expand_length,
      privateVertexCount_cons]
    change _ + (forestLabels source ps).length = _
    rw [ih]
    omega

@[simp] theorem forestParents_length (first : Nat) (plans : List (CenterPlan C)) :
    (forestParents first plans).length = privateVertexCount plans := by
  induction plans generalizing first with
  | nil => rfl
  | cons p ps ih => simp [forestParents, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem forestStarts_length (first : Nat) (plans : List (CenterPlan C)) :
    (forestStarts first plans).length = (forestSlots plans).length := by
  induction plans generalizing first with
  | nil => rfl
  | cons p ps ih => simp [forestStarts, ih]

@[simp] theorem forestRoots_length (first : Nat) (plans : List (CenterPlan C)) :
    (forestRoots first plans).length = plans.length := by
  induction plans generalizing first with
  | nil => rfl
  | cons p ps ih => simp [forestRoots, ih]

theorem forestRoots_getElem (first : Nat) {plans : List (CenterPlan C)} {i : Nat} (hi : i < plans.length) :
    (forestRoots first plans)[i]'(by simpa using hi) = first + privateVertexCount (plans.take i) := by
  induction plans generalizing first i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [forestRoots]
    | succ i =>
      simpa only [forestRoots, List.getElem_cons_succ, List.take_succ_cons,
        privateVertexCount_cons, Nat.add_assoc] using
        ih (first + 1 + total p.branches) (i := i) (by simpa using hi)

def OwnedParents.addForest (forest : OwnedParents C) : List (CenterPlan C) → OwnedParents C
  | [] => forest
  | p :: ps => (forest.addPrivate p.center p.branches).addForest ps

theorem OwnedParents.addForest_parents (forest : OwnedParents C) (plans : List (CenterPlan C)) :
    (forest.addForest plans).parents = forest.parents ++ forestParents forest.parents.length plans := by
  induction plans generalizing forest with
  | nil => simp [OwnedParents.addForest, forestParents]
  | cons p ps ih =>
    rw [OwnedParents.addForest, ih, forest.addPrivate_length, forest.addPrivate_parents]
    simp [forestParents, List.append_assoc]

@[simp] theorem OwnedParents.addForest_length (forest : OwnedParents C) (plans : List (CenterPlan C)) :
    (forest.addForest plans).parents.length = forest.parents.length + privateVertexCount plans := by
  rw [forest.addForest_parents]
  simp

theorem OwnedParents.addForest_owner_old (forest : OwnedParents C) (plans : List (CenterPlan C))
    {v : Nat} (hv : v < forest.parents.length) :
    (forest.addForest plans).owner v = forest.owner v := by
  induction plans generalizing forest with
  | nil => rfl
  | cons p ps ih =>
    rw [OwnedParents.addForest, ih _ (by simp; omega), forest.addPrivate_owner_old p.center p.branches hv]

theorem OwnedParents.addForest_owner_at (forest : OwnedParents C) {plans : List (CenterPlan C)}
    {i v : Nat} (hi : i < plans.length)
    (hlo : forest.parents.length + privateVertexCount (plans.take i) ≤ v)
    (hhi : v < forest.parents.length + privateVertexCount (plans.take (i + 1))) :
    (forest.addForest plans).owner v = plans[i].center := by
  induction plans generalizing forest i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      have hl : forest.parents.length ≤ v := by simpa using hlo
      have hh : v < (forest.addPrivate p.center p.branches).parents.length := by simpa [Nat.add_assoc] using hhi
      rw [OwnedParents.addForest, OwnedParents.addForest_owner_old _ _ hh,
        forest.addPrivate_owner_new p.center p.branches hl]
      rfl
    | succ i =>
      apply ih (forest.addPrivate p.center p.branches) (by simpa using hi)
      · simpa only [OwnedParents.addPrivate_length, List.take_succ_cons, privateVertexCount_cons,
          Nat.add_assoc] using hlo
      · simpa only [OwnedParents.addPrivate_length, List.take_succ_cons, privateVertexCount_cons,
          Nat.add_assoc] using hhi

end BuyAtBulkTight.Execution.PhysicalForest
