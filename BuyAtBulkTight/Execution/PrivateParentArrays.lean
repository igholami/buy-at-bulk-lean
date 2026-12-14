import BuyAtBulkTight.Execution.ParentOwnership
import BuyAtBulkTight.Execution.CompactIntervals

/-!
# The literal parent words of shared private prefix branches

Each descriptor contributes one chain attached to the same existing center root.
The start array records the physical index of that chain. These are the exact
arrays written by the private-branch program, including zero-length slots; no
fresh copy is introduced for a shorter request on an existing branch.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals

def branchParents (first root : Nat) : List Interval → List Nat
  | [] => []
  | d :: ds => chainParents first root d.length ++ branchParents (first + d.length) root ds

def branchStarts (first : Nat) : List Interval → List Nat
  | [] => []
  | d :: ds => first :: branchStarts (first + d.length) ds

@[simp] theorem branchParents_length (first root : Nat) (ds : List Interval) :
    (branchParents first root ds).length = total ds := by
  induction ds generalizing first with
  | nil => rfl
  | cons d ds ih => simp [branchParents, ih]

@[simp] theorem branchStarts_length (first : Nat) (ds : List Interval) :
    (branchStarts first ds).length = ds.length := by
  induction ds generalizing first with
  | nil => rfl
  | cons d ds ih => simp [branchStarts, ih]

theorem branchStarts_getElem (first : Nat) {ds : List Interval} {i : Nat} (hi : i < ds.length) :
    (branchStarts first ds)[i]'(by simpa using hi) = first + total (ds.take i) := by
  induction ds generalizing first i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [branchStarts]
    | succ i =>
      simpa only [branchStarts, List.getElem_cons_succ, List.take_succ_cons, total_cons, Nat.add_assoc] using
        ih (first + d.length) (i := i) (by simpa using hi)

theorem ParentValid.append_branches {parents : List Nat} (hv : ParentValid parents)
    (root : Nat) (hr : root < parents.length) (ds : List Interval) :
    ParentValid (parents ++ branchParents parents.length root ds) := by
  induction ds generalizing parents with
  | nil => simpa [branchParents] using hv
  | cons d ds ih =>
    have hfirst := hv.append_chain root d.length hr.le
    have hroot : root < (parents ++ chainParents parents.length root d.length).length := by simp; omega
    have hh := ih hfirst hroot
    simpa only [branchParents, List.length_append, chainParents_length, List.append_assoc] using hh

theorem private_branches_acyclic {parents : List Nat} (hv : ParentValid parents)
    (root : Nat) (hr : root < parents.length) (ds : List Interval) :
    (parentGraph (parents ++ branchParents parents.length root ds)).IsAcyclic :=
  parentGraph_acyclic (hv.append_branches root hr ds)

def OwnedParents.appendBranches {C : Type} (forest : OwnedParents C) (root : Nat)
    (hr : root < forest.parents.length) : List Interval → OwnedParents C
  | [] => forest
  | d :: ds => (forest.append root d.length hr).appendBranches root
      (by simp; omega) ds

theorem OwnedParents.appendBranches_parents {C : Type} (forest : OwnedParents C) (root : Nat)
    (hr : root < forest.parents.length) (ds : List Interval) :
    (forest.appendBranches root hr ds).parents = forest.parents ++ branchParents forest.parents.length root ds := by
  induction ds generalizing forest with
  | nil => simp [OwnedParents.appendBranches, branchParents]
  | cons d ds ih =>
    rw [OwnedParents.appendBranches, ih]
    simp [OwnedParents.append, branchParents, List.append_assoc]

theorem OwnedParents.appendBranches_owner_old {C : Type} (forest : OwnedParents C) (root : Nat)
    (hr : root < forest.parents.length) (ds : List Interval) {v : Nat} (hv : v < forest.parents.length) :
    (forest.appendBranches root hr ds).owner v = forest.owner v := by
  induction ds generalizing forest with
  | nil => rfl
  | cons d ds ih =>
    rw [OwnedParents.appendBranches, ih (forest.append root d.length hr) _ (by simp; omega),
      forest.append_owner_old root d.length hr hv]

theorem OwnedParents.appendBranches_owner_new {C : Type} (forest : OwnedParents C) (root : Nat)
    (hr : root < forest.parents.length) (ds : List Interval) (hne : ds ≠ []) {v : Nat}
    (hv : forest.parents.length ≤ v) :
    (forest.appendBranches root hr ds).owner v = forest.owner root := by
  induction ds generalizing forest with
  | nil => contradiction
  | cons d ds ih =>
    cases ds with
    | nil => exact forest.append_owner_new root d.length hr hv
    | cons e es =>
      by_cases hinside : v < (forest.append root d.length hr).parents.length
      · rw [OwnedParents.appendBranches,
          OwnedParents.appendBranches_owner_old _ _ _ _ hinside,
          forest.append_owner_new root d.length hr hv]
      · rw [OwnedParents.appendBranches, ih _ _ (by simp) (by omega),
          forest.append_owner_old root d.length hr hr]

end BuyAtBulkTight.Execution.PhysicalForest
