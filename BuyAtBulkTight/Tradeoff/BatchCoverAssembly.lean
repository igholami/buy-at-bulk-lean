import BuyAtBulkTight.Spanner.CoverAssembly

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace TreeFamily
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C) (cluster : C → K)

/-- Actual routes of a chosen ball; at most g squared outgoing links are
purchased per cluster by the finite survivor sweep. -/
structure TradeoffBallRoutes (g : ℝ) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster} (B : F.CoverBall cluster a gamma S)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) where
  selected : Finset F.Link
  in_trees : ∀ e ∈ selected, e.1 ∈ S.trees
  route : ∀ t ∈ B.removed, SelectedLinkWalk (F.clusterLinkSystem cluster)
    (cluster (F.occurrence t (left t))) (cluster (F.occurrence t (right t)))
  supported : ∀ t ht, (route t ht).UsesOnly selected
  buying : (∑ e ∈ selected, F.bottleneck price e) ≤
    g^2 * ∑ c ∈ B.outer, (F.activityNN S.trees cluster price hp c : ℝ)

namespace CoverProcess
variable {F cluster} {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster}
  (P : F.CoverProcess cluster a gamma S) (g : ℝ)
  (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (left right : (t : Fin F.count) → Fin (F.occCount t))
  (R : ∀ i : Fin P.balls.length, F.TradeoffBallRoutes cluster g price hp (P.entry i).2 left right)

def batchSelected : Finset F.Link := Finset.univ.biUnion (fun i => (R i).selected)

def batchRoute (t : Fin F.count) (ht : t ∈ S.trees) :
    SelectedLinkWalk (F.clusterLinkSystem cluster)
      (cluster (F.occurrence t (left t))) (cluster (F.occurrence t (right t))) :=
  (R (P.assignedIndex t ht)).route t (P.assignedIndex_spec t ht)

theorem batch_supported (t : Fin F.count) (ht : t ∈ S.trees) :
    (P.batchRoute g price hp left right R t ht).UsesOnly (P.batchSelected g price hp left right R) := by
  intro e he
  exact Finset.mem_biUnion.mpr ⟨P.assignedIndex t ht,Finset.mem_univ _,
    (R (P.assignedIndex t ht)).supported t (P.assignedIndex_spec t ht) e he⟩

theorem batch_in_trees : ∀ e ∈ P.batchSelected g price hp left right R, e.1 ∈ S.trees := by
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact P.ball_trees_subset _ (P.entry_mem i) ((R i).in_trees e hi)

theorem batch_buying :
    (∑ e ∈ P.batchSelected g price hp left right R, F.bottleneck price e) ≤
      g^2 * ∑ i : Fin P.balls.length, ∑ c ∈ (P.entry i).2.outer,
        (F.activityNN (P.entry i).1.trees cluster price hp c : ℝ) := by
  apply (sum_biUnion_le Finset.univ (fun i => (R i).selected) (F.bottleneck price)
    (fun e => walkBottleneck_nonneg _ _)).trans
  calc
    (∑ i, ∑ e ∈ (R i).selected, F.bottleneck price e) ≤
        ∑ i, g^2 * ∑ c ∈ (P.entry i).2.outer,
          (F.activityNN (P.entry i).1.trees cluster price hp c : ℝ) :=
      Finset.sum_le_sum (fun i _ => (R i).buying)
    _ = _ := (Finset.mul_sum _ _ _).symm

end CoverProcess
end TreeFamily
end
end BuyAtBulkTight.Spanner
