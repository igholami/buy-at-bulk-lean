import BuyAtBulkTight.Execution.ExactMergeLinks

/-!
# Lifting the actual selected forest to physical copies

Private prefix trees and pendant middle copies form the initial physical forest.
Their internal edges stay within one original center. The final attachment edge
for each selected link has precisely that link's two center owners. The theorem
below proves that adding these physical attachment edges is acyclic, from the
actual selected-ID simplicity and original forest. It does not infer this from a
projection that could silently discard parallel selected links.
-/

namespace BuyAtBulkTight.Execution.MergeForest

open BuyAtBulkTight.Spanner

variable {C V E : Type} [DecidableEq C] [DecidableEq V] [DecidableEq E]

theorem selectedGraph_mono (links : LinkSystem C E) {first second : Finset E}
    (h : first ⊆ second) : links.selectedGraph first ≤ links.selectedGraph second := by
  intro a b hab
  obtain ⟨hne, hdir | hdir⟩ := hab
  · obtain ⟨e, he, ha, hb⟩ := hdir
    exact ⟨hne, Or.inl ⟨e, h he, ha, hb⟩⟩
  · obtain ⟨e, he, ha, hb⟩ := hdir
    exact ⟨hne, Or.inr ⟨e, h he, ha, hb⟩⟩

/-- A selected ID cannot close a path made of other selected IDs. -/
theorem selected_link_not_reachable_before (links : LinkSystem C E)
    {selected before : Finset E} (hsimple : SelectedSimple links selected)
    (hforest : (links.selectedGraph selected).IsAcyclic) (hsub : before ⊆ selected)
    {e : E} (he : e ∈ selected) (hnot : e ∉ before) :
    ¬ (links.selectedGraph before).Reachable (links.left e) (links.right e) := by
  have heAdj : (links.selectedGraph selected).Adj (links.left e) (links.right e) :=
    ⟨hsimple.nonloop e he, Or.inl ⟨e, he, rfl, rfl⟩⟩
  have hEdgeLe : SimpleGraph.edge (links.left e) (links.right e) ≤ links.selectedGraph selected := by
    intro a b hab
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ := (SimpleGraph.edge_adj _ _ _ _).mp hab
    · exact heAdj
    · exact heAdj.symm
  have hsmall : (links.selectedGraph before ⊔ SimpleGraph.edge (links.left e) (links.right e)).IsAcyclic :=
    hforest.anti (sup_le (selectedGraph_mono links hsub) hEdgeLe)
  have hnoEdge : ¬ (links.selectedGraph before).Adj (links.left e) (links.right e) := by
    rintro ⟨_, hdir | hdir⟩
    · obtain ⟨f, hf, ha, hb⟩ := hdir
      have hfe := hsimple.unique f (hsub hf) e he (Or.inl ⟨ha, hb⟩)
      exact hnot (hfe ▸ hf)
    · obtain ⟨f, hf, ha, hb⟩ := hdir
      have hfe := hsimple.unique f (hsub hf) e he (Or.inr ⟨ha, hb⟩)
      exact hnot (hfe ▸ hf)
  intro hreach
  rcases (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp hsmall).2 hreach with heq | hadj
  · exact hsimple.nonloop e he heq
  · exact hnoEdge hadj

theorem reachable_projection {source : SimpleGraph V} {target : SimpleGraph C}
    (owner : V → C)
    (hedge : ∀ {a b}, source.Adj a b → target.Reachable (owner a) (owner b))
    {a b : V} (hreach : source.Reachable a b) : target.Reachable (owner a) (owner b) := by
  obtain ⟨walk⟩ := hreach
  induction walk with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons edge tail ih => exact (hedge edge).trans ih

theorem replacement_reachable (links : LinkSystem C E) (owner : V → C)
    (localGraph : SimpleGraph V) (within : ∀ {a b}, localGraph.Adj a b → owner a = owner b)
    (ends : E → V × V) (selected : Finset E)
    (endpoints : ∀ e ∈ selected, owner (ends e).1 = links.left e ∧ owner (ends e).2 = links.right e)
    {a b : V} (hreach : (localGraph ⊔ addedGraph selected ends).Reachable a b) :
    (links.selectedGraph selected).Reachable (owner a) (owner b) := by
  apply reachable_projection owner (source := localGraph ⊔ addedGraph selected ends) _ hreach
  intro a b hab
  rcases hab with hprivate | hlink
  · rw [within hprivate]
  · obtain ⟨_, hdir | hdir⟩ := hlink
    · obtain ⟨e, he, rfl, rfl⟩ := hdir
      rw [(endpoints e he).1, (endpoints e he).2]
      exact (links.selectedEdgeWalk selected e he).reachable
    · obtain ⟨e, he, rfl, rfl⟩ := hdir
      rw [(endpoints e he).1, (endpoints e he).2]
      exact (links.selectedEdgeWalk selected e he).reachable.symm

/-- Replacing the selected forest's vertices by disjoint private forests and each
selected link by an attachment between its actual endpoint owners preserves
acyclicity. Pendant middle vertices may be included in `private` under the source
owner before the final attachment edge is added. -/
theorem replacement_acyclic (links : LinkSystem C E) (owner : V → C)
    (localGraph : SimpleGraph V) (hprivate : localGraph.IsAcyclic)
    (within : ∀ {a b}, localGraph.Adj a b → owner a = owner b)
    (ends : E → V × V) (selected : Finset E)
    (endpoints : ∀ e ∈ selected, owner (ends e).1 = links.left e ∧ owner (ends e).2 = links.right e)
    (hsimple : SelectedSimple links selected) (hforest : (links.selectedGraph selected).IsAcyclic) :
    (localGraph ⊔ addedGraph selected ends).IsAcyclic := by
  have all : ∀ chosen : Finset E, chosen ⊆ selected →
      (localGraph ⊔ addedGraph chosen ends).IsAcyclic := by
    intro chosen
    induction chosen using Finset.induction_on with
    | empty => intro _; simpa using hprivate
    | @insert e chosen hnot ih =>
      intro hsub
      have hchosen : chosen ⊆ selected := fun f hf => hsub (Finset.mem_insert_of_mem hf)
      have he := hsub (Finset.mem_insert_self e chosen)
      rw [addedGraph_insert, ← sup_assoc]
      apply (ih hchosen).sup_edge_of_not_reachable
      intro hreach
      have hp := replacement_reachable links owner localGraph within ends chosen
        (fun f hf => endpoints f (hchosen hf)) hreach
      rw [(endpoints e he).1, (endpoints e he).2] at hp
      exact selected_link_not_reachable_before links hsimple hforest hchosen he hnot hp
  exact all selected (fun _ h => h)

end BuyAtBulkTight.Execution.MergeForest
