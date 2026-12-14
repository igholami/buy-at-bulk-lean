import BuyAtBulkTight.Spanner.BallBuying

set_option autoImplicit false

/-! Combining the actual routes of the disjointly assigned request trees.
Buying is subadditive over the selected-link union; each original tree uses
its unique assigned ball. -/
namespace BuyAtBulkTight.Spanner
open scoped BigOperators goldenRatio
noncomputable section
attribute [local instance] Classical.propDecidable

theorem sum_biUnion_le {I E : Type*} [DecidableEq I] [DecidableEq E]
    (indices : Finset I) (sets : I → Finset E) (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) :
    (∑ e ∈ indices.biUnion sets, price e) ≤ ∑ i ∈ indices, ∑ e ∈ sets i, price e := by
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert i rest hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := sets i) (s₂ := rest.biUnion sets) (f := price)
    have hn : 0 ≤ ∑ e ∈ sets i ∩ rest.biUnion sets, price e := Finset.sum_nonneg (fun e _ => hp e)
    linarith

namespace TreeFamily
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C) (cluster : C → K)

structure BallRoutes (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster} (B : F.CoverBall cluster a gamma S)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) where
  selected : Finset F.Link
  in_trees : ∀ e ∈ selected, e.1 ∈ S.trees
  route : ∀ t ∈ B.removed, SelectedLinkWalk (F.clusterLinkSystem cluster)
    (cluster (F.occurrence t (left t))) (cluster (F.occurrence t (right t)))
  supported : ∀ t ht, (route t ht).UsesOnly selected
  buying : (∑ e ∈ selected, F.bottleneck price e) ≤
    ∑ c ∈ B.outer, (F.activityNN S.trees cluster price hp c : ℝ)

namespace CoverProcess
variable {F cluster} {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster}
  (P : F.CoverProcess cluster a gamma S)

theorem removed_in_start (i : Fin P.balls.length) (t : Fin F.count)
    (ht : t ∈ (P.entry i).2.removed) : t ∈ S.trees :=
  P.ball_trees_subset _ (P.entry_mem i) (Finset.mem_filter.mp ht).1

theorem union_removed : Finset.univ.biUnion (fun i : Fin P.balls.length => (P.entry i).2.removed) = S.trees := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    exact P.removed_in_start i t hi
  · intro ht
    exact Finset.mem_biUnion.mpr ⟨P.assignedIndex t ht,Finset.mem_univ _,P.assignedIndex_spec t ht⟩

theorem sum_removed {M : Type*} [AddCommMonoid M] (f : Fin F.count → M) :
    (∑ i : Fin P.balls.length, ∑ t ∈ (P.entry i).2.removed, f t) = ∑ t ∈ S.trees, f t := by
  rw [← Finset.sum_biUnion (fun i hi j hj hne => P.removed_indices_disjoint i j hne), P.union_removed]

variable (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (left right : (t : Fin F.count) → Fin (F.occCount t))
  (R : ∀ i : Fin P.balls.length, F.BallRoutes cluster price hp (P.entry i).2 left right)

def routedSelected : Finset F.Link := Finset.univ.biUnion (fun i => (R i).selected)

def routedRoute (t : Fin F.count) (ht : t ∈ S.trees) :
    SelectedLinkWalk (F.clusterLinkSystem cluster)
      (cluster (F.occurrence t (left t))) (cluster (F.occurrence t (right t))) :=
  (R (P.assignedIndex t ht)).route t (P.assignedIndex_spec t ht)

theorem routed_supported (t : Fin F.count) (ht : t ∈ S.trees) :
    (P.routedRoute price hp left right R t ht).UsesOnly (P.routedSelected price hp left right R) := by
  intro e he
  exact Finset.mem_biUnion.mpr ⟨P.assignedIndex t ht,Finset.mem_univ _,
    (R (P.assignedIndex t ht)).supported t (P.assignedIndex_spec t ht) e he⟩

theorem routed_in_trees : ∀ e ∈ P.routedSelected price hp left right R, e.1 ∈ S.trees := by
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact P.ball_trees_subset _ (P.entry_mem i) ((R i).in_trees e hi)

theorem routed_buying :
    (∑ e ∈ P.routedSelected price hp left right R, F.bottleneck price e) ≤
      ∑ i : Fin P.balls.length, ∑ c ∈ (P.entry i).2.outer,
        (F.activityNN (P.entry i).1.trees cluster price hp c : ℝ) := by
  apply (sum_biUnion_le Finset.univ (fun i => (R i).selected) (F.bottleneck price)
    (fun e => walkBottleneck_nonneg _ _)).trans
  exact Finset.sum_le_sum (fun i _ => (R i).buying)

theorem routedRoute_eq_local (i : Fin P.balls.length) (t : Fin F.count)
    (ht : t ∈ (P.entry i).2.removed) :
    P.routedRoute price hp left right R t (P.removed_in_start i t ht) = (R i).route t ht := by
  have hi := P.assignedIndex_unique t (P.removed_in_start i t ht) i ht
  have he : (⟨P.assignedIndex t (P.removed_in_start i t ht),
      P.assignedIndex_spec t (P.removed_in_start i t ht)⟩ :
      {j : Fin P.balls.length // t ∈ (P.entry j).2.removed}) = ⟨i,ht⟩ := Subtype.ext hi.symm
  unfold routedRoute
  exact congrArg (fun j : {j : Fin P.balls.length // t ∈ (P.entry j).2.removed} =>
    (R j.val).route t j.property) he

end CoverProcess
end TreeFamily
end
end BuyAtBulkTight.Spanner
