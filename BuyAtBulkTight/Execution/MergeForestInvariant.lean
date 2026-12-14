import BuyAtBulkTight.Spanner.MergeStep
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The forest invariant for actual star additions

This invariant is derived from one edge per leaf and the existing star separation
rule. It is not asserted for arbitrary `StarConnections.selected`, which is allowed
to contain unused links, or for arbitrary abstract `MergeRun` steps.
-/

namespace BuyAtBulkTight.Execution.MergeForest

open BuyAtBulkTight.Spanner

variable {V K ι : Type} [DecidableEq V] [DecidableEq K] [DecidableEq ι]

def addedGraph (chosen : Finset ι) (ends : ι → V × V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => ∃ i ∈ chosen, (ends i).1 = a ∧ (ends i).2 = b

@[simp] theorem addedGraph_empty (ends : ι → V × V) : addedGraph ∅ ends = ⊥ := by
  ext a b
  simp [addedGraph, SimpleGraph.fromRel_adj]

theorem addedGraph_insert (chosen : Finset ι) (ends : ι → V × V) (i : ι) :
    addedGraph (insert i chosen) ends =
      addedGraph chosen ends ⊔ SimpleGraph.edge (ends i).1 (ends i).2 := by
  ext a b
  simp only [addedGraph, SimpleGraph.fromRel_adj, SimpleGraph.sup_adj,
    SimpleGraph.edge_adj, Finset.mem_insert]
  aesop

theorem reachable_equal {G : SimpleGraph V} (cluster : V → K)
    (hedge : ∀ {a b}, G.Adj a b → cluster a = cluster b) {a b : V}
    (hreach : G.Reachable a b) : cluster a = cluster b := by
  obtain ⟨walk⟩ := hreach
  induction walk with
  | nil => rfl
  | cons edge tail ih => exact (hedge edge).trans ih

variable {leaves : Finset K} (center : K → K) (cluster : V → K)
    (ends : leaves → V × V)

def processed (chosen : Finset leaves) : Finset K := chosen.image Subtype.val

theorem processed_subset (chosen : Finset leaves) : processed chosen ⊆ leaves := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  exact v.property

theorem processed_leaf_iff (chosen : Finset leaves) (v : leaves) :
    v.val ∈ processed chosen ↔ v ∈ chosen := by
  simp only [processed, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, heq⟩
    exact (Subtype.ext heq) ▸ hu
  · intro hv
    exact ⟨v, hv, rfl⟩

@[simp] theorem processed_univ : processed (Finset.univ : Finset leaves) = leaves := by
  ext x
  simp [processed]

theorem star_compatible (G : SimpleGraph V)
    (old : ∀ {a b}, G.Adj a b → cluster a = cluster b)
    (separated : ∀ v ∈ leaves, center v ∉ leaves)
    (endpoints : ∀ v : leaves,
      (cluster (ends v).1 = v.val ∧ cluster (ends v).2 = center v.val) ∨
      (cluster (ends v).2 = v.val ∧ cluster (ends v).1 = center v.val))
    (chosen : Finset leaves) :
    ∀ {a b}, (G ⊔ addedGraph chosen ends).Adj a b →
      mergeMap (processed chosen) center (cluster a) =
        mergeMap (processed chosen) center (cluster b) := by
  intro a b hab
  rcases hab with hab | hab
  · rw [old hab]
  · obtain ⟨hne, hforward | hbackward⟩ := hab
    all_goals
      obtain ⟨v, hv, hvleft, hvright⟩ := ‹∃ i ∈ chosen, _›
      have hin : v.val ∈ processed chosen := (processed_leaf_iff chosen v).mpr hv
      have hout : center v.val ∉ processed chosen :=
        fun hm => separated v.val v.property (processed_subset chosen hm)
      rcases endpoints v with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;>
        simp_all [mergeMap]

/-- Adding one spoke for each separated leaf cannot introduce a cycle into the old
forest. The proof adds the actual edges, using unchanged old component labels to show
that every added spoke joins two components that are still distinct. -/
theorem star_additions_acyclic (G : SimpleGraph V) (hforest : G.IsAcyclic)
    (old : ∀ {a b}, G.Adj a b → cluster a = cluster b)
    (separated : ∀ v ∈ leaves, center v ∉ leaves)
    (endpoints : ∀ v : leaves,
      (cluster (ends v).1 = v.val ∧ cluster (ends v).2 = center v.val) ∨
      (cluster (ends v).2 = v.val ∧ cluster (ends v).1 = center v.val))
    (chosen : Finset leaves) : (G ⊔ addedGraph chosen ends).IsAcyclic := by
  induction chosen using Finset.induction_on with
  | empty => simpa using hforest
  | @insert v chosen hv ih =>
    rw [addedGraph_insert, ← sup_assoc]
    apply ih.sup_edge_of_not_reachable
    intro hreach
    have he := reachable_equal (mergeMap (processed chosen) center ∘ cluster)
      (star_compatible center cluster ends G old separated endpoints chosen) hreach
    have hleaf : v.val ∉ processed chosen :=
      fun hm => hv ((processed_leaf_iff chosen v).mp hm)
    have hcenter : center v.val ∉ processed chosen :=
      fun hm => separated v.val v.property (processed_subset chosen hm)
    have hne : v.val ≠ center v.val := fun h => separated v.val v.property (h ▸ v.property)
    rcases endpoints v with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;>
      simp_all [Function.comp_apply, mergeMap]

variable {E : Type} [DecidableEq E]

theorem selectedGraph_union (links : LinkSystem V E) (old added : Finset E) :
    links.selectedGraph (old ∪ added) = links.selectedGraph old ⊔ links.selectedGraph added := by
  ext a b
  simp only [LinkSystem.selectedGraph, SimpleGraph.fromRel_adj, SimpleGraph.sup_adj,
    Finset.mem_union]
  aesop

@[simp] theorem selectedGraph_empty (links : LinkSystem V E) :
    links.selectedGraph ∅ = ⊥ := by
  ext a b
  simp [LinkSystem.selectedGraph, SimpleGraph.fromRel_adj]

theorem selectedGraph_image [Fintype ι] (links : LinkSystem V E) (edge : ι → E) :
    links.selectedGraph (Finset.univ.image edge) =
      addedGraph Finset.univ (fun i => (links.left (edge i), links.right (edge i))) := by
  ext a b
  simp only [LinkSystem.selectedGraph, addedGraph, SimpleGraph.fromRel_adj,
    Finset.mem_image, Finset.mem_univ, true_and]
  aesop

end BuyAtBulkTight.Execution.MergeForest
