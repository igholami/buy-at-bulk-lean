import BuyAtBulkTight.Execution.PrivateForestArrays
import BuyAtBulkTight.Execution.OptionalForestOwners

/-!
# Literal arrays of selected middle copies and final attachment edges

Each plan retains its original selected-link identity. Its left and right words
are saved private-prefix endpoints. Fresh chain words are appended in plan order,
and the final edge joins the returned last chain index to the saved right endpoint.
No original link is identified merely by its projected endpoint pair.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals

structure MiddlePlan (E : Type) where
  id : E
  intervals : List Interval
  left : Nat
  right : Nat

variable {C E : Type}

def middleSlots (plans : List (MiddlePlan E)) : List Interval := plans.flatMap MiddlePlan.intervals

def middleVertexCount (plans : List (MiddlePlan E)) : Nat := total (middleSlots plans)

def middleLabels (source : List Nat) (plans : List (MiddlePlan E)) : List Nat :=
  expand source (middleSlots plans)

def middleParents (first : Nat) : List (MiddlePlan E) → List Nat
  | [] => []
  | p :: ps => chainParents first p.left (total p.intervals) ++
      middleParents (first + total p.intervals) ps

def middleLast (first : Nat) (p : MiddlePlan E) : Nat :=
  if total p.intervals = 0 then p.left else first + total p.intervals - 1

def middleEnds (first : Nat) : List (MiddlePlan E) → List (E × Nat × Nat)
  | [] => []
  | p :: ps => (p.id, middleLast first p, p.right) ::
      middleEnds (first + total p.intervals) ps

@[simp] theorem middleSlots_nil : middleSlots ([] : List (MiddlePlan E)) = [] := rfl

@[simp] theorem middleSlots_cons (p : MiddlePlan E) (ps : List (MiddlePlan E)) :
    middleSlots (p :: ps) = p.intervals ++ middleSlots ps := rfl

@[simp] theorem middleVertexCount_nil : middleVertexCount ([] : List (MiddlePlan E)) = 0 := rfl

@[simp] theorem middleVertexCount_cons (p : MiddlePlan E) (ps : List (MiddlePlan E)) :
    middleVertexCount (p :: ps) = total p.intervals + middleVertexCount ps := by
  simp only [middleVertexCount, middleSlots_cons, total_append_eq]

theorem middleVertexCount_eq_sum (plans : List (MiddlePlan E)) :
    middleVertexCount plans = (plans.map (fun p => total p.intervals)).sum := by
  induction plans with
  | nil => rfl
  | cons p ps ih => simp [ih]

theorem middleVertexCount_ge_length (plans : List (MiddlePlan E))
    (hpositive : ∀ p ∈ plans, 0 < total p.intervals) : plans.length ≤ middleVertexCount plans := by
  induction plans with
  | nil => simp
  | cons p ps ih =>
    have hp := hpositive p (by simp)
    have ht := ih (fun q hq => hpositive q (by simp [hq]))
    simp only [List.length_cons, middleVertexCount_cons]
    omega

@[simp] theorem middleLabels_length (source : List Nat) (plans : List (MiddlePlan E)) :
    (middleLabels source plans).length = middleVertexCount plans := expand_length _ _

@[simp] theorem middleLabels_nil (source : List Nat) : middleLabels source ([] : List (MiddlePlan E)) = [] := rfl

@[simp] theorem middleLabels_cons (source : List Nat) (p : MiddlePlan E) (ps : List (MiddlePlan E)) :
    middleLabels source (p :: ps) = expand source p.intervals ++ middleLabels source ps := by
  simp only [middleLabels, middleSlots_cons, expand_append]

@[simp] theorem middleParents_length (first : Nat) (plans : List (MiddlePlan E)) :
    (middleParents first plans).length = middleVertexCount plans := by
  induction plans generalizing first with
  | nil => rfl
  | cons p ps ih => simp [middleParents, ih]

@[simp] theorem middleEnds_length (first : Nat) (plans : List (MiddlePlan E)) :
    (middleEnds first plans).length = plans.length := by
  induction plans generalizing first with
  | nil => rfl
  | cons p ps ih => simp [middleEnds, ih]

theorem middleEnds_ids (first : Nat) (plans : List (MiddlePlan E)) :
    (middleEnds first plans).map Prod.fst = plans.map MiddlePlan.id := by
  induction plans generalizing first with
  | nil => rfl
  | cons p ps ih => simp [middleEnds, ih]

theorem middleEnds_getElem (first : Nat) {plans : List (MiddlePlan E)} {i : Nat} (hi : i < plans.length) :
    (middleEnds first plans)[i]'(by simpa using hi) =
      (plans[i].id, middleLast (first + middleVertexCount (plans.take i)) plans[i], plans[i].right) := by
  induction plans generalizing first i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [middleEnds]
    | succ i =>
      simpa only [middleEnds, List.getElem_cons_succ, List.take_succ_cons,
        middleVertexCount_cons, Nat.add_assoc] using
        ih (first + total p.intervals) (i := i) (by simpa using hi)

def MiddlePlan.Before (first : Nat) (p : MiddlePlan E) : Prop := p.left < first ∧ p.right < first

theorem MiddlePlan.Before.mono {first next : Nat} {p : MiddlePlan E}
    (h : p.Before first) (hle : first ≤ next) : p.Before next :=
  ⟨h.1.trans_le hle, h.2.trans_le hle⟩

def OwnedParents.addMiddles (forest : OwnedParents C) (plans : List (MiddlePlan E))
    (hbefore : ∀ p ∈ plans, p.Before forest.parents.length) : OwnedParents C :=
  match plans with
  | [] => forest
  | p :: ps =>
    let next := forest.append p.left (total p.intervals) (hbefore p (by simp)).1
    next.addMiddles ps (fun q hq => (hbefore q (by simp [hq])).mono (by simp [next]))

theorem OwnedParents.addMiddles_parents (forest : OwnedParents C) (plans : List (MiddlePlan E))
    (hbefore : ∀ p ∈ plans, p.Before forest.parents.length) :
    (forest.addMiddles plans hbefore).parents = forest.parents ++ middleParents forest.parents.length plans := by
  induction plans generalizing forest with
  | nil => simp [OwnedParents.addMiddles, middleParents]
  | cons p ps ih =>
    rw [OwnedParents.addMiddles, ih]
    simp [OwnedParents.append, middleParents, List.append_assoc]

@[simp] theorem OwnedParents.addMiddles_length (forest : OwnedParents C) (plans : List (MiddlePlan E))
    (hbefore : ∀ p ∈ plans, p.Before forest.parents.length) :
    (forest.addMiddles plans hbefore).parents.length = forest.parents.length + middleVertexCount plans := by
  rw [forest.addMiddles_parents plans hbefore]
  simp

theorem OwnedParents.addMiddles_owner_old (forest : OwnedParents C) (plans : List (MiddlePlan E))
    (hbefore : ∀ p ∈ plans, p.Before forest.parents.length) {v : Nat} (hv : v < forest.parents.length) :
    (forest.addMiddles plans hbefore).owner v = forest.owner v := by
  induction plans generalizing forest with
  | nil => rfl
  | cons p ps ih =>
    rw [OwnedParents.addMiddles, ih _ _ (by simp; omega)]
    exact forest.append_owner_old _ _ _ hv

theorem middleLast_lt (first : Nat) (p : MiddlePlan E) (hleft : p.left < first) :
    middleLast first p < first + total p.intervals := by
  unfold middleLast
  split_ifs <;> omega

theorem OwnedParents.addMiddles_end_owners (forest : OwnedParents C) (plans : List (MiddlePlan E))
    (hbefore : ∀ p ∈ plans, p.Before forest.parents.length) {i : Nat} (hi : i < plans.length) :
    (forest.addMiddles plans hbefore).owner ((middleEnds forest.parents.length plans)[i]'(by simpa using hi)).2.1 =
        forest.owner plans[i].left ∧
      (forest.addMiddles plans hbefore).owner ((middleEnds forest.parents.length plans)[i]'(by simpa using hi)).2.2 =
        forest.owner plans[i].right := by
  induction plans generalizing forest i with
  | nil => simp at hi
  | cons p ps ih =>
    have hp := hbefore p (by simp)
    cases i with
    | zero =>
      simp only [middleEnds, List.getElem_cons_zero, OwnedParents.addMiddles]
      rw [OwnedParents.addMiddles_owner_old _ _ _ (by simpa using middleLast_lt forest.parents.length p hp.1),
        OwnedParents.addMiddles_owner_old _ _ _ (by have := hp.2; simp; omega)]
      exact ⟨forest.append_last_owner _ _ _, forest.append_owner_old _ _ _ hp.2⟩
    | succ i =>
      have hh := ih (forest.append p.left (total p.intervals) hp.1)
        (fun q hq => (hbefore q (by simp [hq])).mono (by simp)) (by simpa using hi)
      have hi' : i < ps.length := by simpa using hi
      have hq := hbefore ps[i] (by simp [List.getElem_mem hi'])
      simpa only [OwnedParents.addMiddles, middleEnds, List.getElem_cons_succ,
        OwnedParents.append_length, forest.append_owner_old _ _ _ hq.1,
        forest.append_owner_old _ _ _ hq.2] using hh

end BuyAtBulkTight.Execution.PhysicalForest
