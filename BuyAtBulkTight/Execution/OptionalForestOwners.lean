import BuyAtBulkTight.Execution.ParentOwnership

/-!
# Empty-safe center ownership for global forest assembly

An initially empty physical array can use `none` as its owner annotation. Every
allocated center component receives `some center`. The final attachment theorem
handles the empty center/link case directly and derives acyclicity for the actual
nonempty selected-ID forest, without assuming an inhabitant of the center type.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Spanner

def emptyOwned (C : Type) : OwnedParents (Option C) where
  parents := []
  owner := fun _ => none
  valid := by intro i hi; simp at hi
  owned := by intro i hi; simp at hi

theorem owned_replacement_acyclic {C E : Type} [DecidableEq C] [DecidableEq E]
    (links : LinkSystem C E) (forest : OwnedParents (Option C)) (ends : E → Nat × Nat)
    (selected : Finset E)
    (endpoints : ∀ e ∈ selected,
      forest.owner (ends e).1 = some (links.left e) ∧ forest.owner (ends e).2 = some (links.right e))
    (hsimple : MergeForest.SelectedSimple links selected)
    (hforest : (links.selectedGraph selected).IsAcyclic) :
    (parentGraph forest.parents ⊔ MergeForest.addedGraph selected ends).IsAcyclic := by
  classical
  by_cases hz : selected = ∅
  · subst selected
    simpa using forest.acyclic
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hz
    let owner : Nat → C := fun v => (forest.owner v).getD (links.left e)
    apply MergeForest.replacement_acyclic links owner (parentGraph forest.parents) forest.acyclic
      (fun hab => congrArg (fun c : Option C => c.getD (links.left e)) (forest.owned.adj hab))
      ends selected _ hsimple hforest
    intro f hf
    simp [owner, (endpoints f hf).1, (endpoints f hf).2]

end BuyAtBulkTight.Execution.PhysicalForest
