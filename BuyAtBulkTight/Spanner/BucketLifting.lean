import BuyAtBulkTight.Spanner.BucketRouting
import BuyAtBulkTight.Spanner.MergeRun

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] {F : TreeFamily C}
  {price allowance : C → ℝ} {length : F.Link → ℝ} {hp : ∀ c, 0 ≤ price c} {previous P : ℝ}
namespace MergeState

def liftRequest (S : F.MergeState price allowance length hp previous P)
    (t : Fin F.count) (left right : Fin (F.occCount t))
    (route : SelectedLinkWalk (F.clusterLinkSystem S.cluster)
      (S.cluster (F.occurrence t left)) (S.cluster (F.occurrence t right))) :
    SelectedLinkWalk F.pointLinks (F.occurrence t left) (F.occurrence t right) :=
  liftClusters S.within route (F.occurrence t left) (F.occurrence t right) rfl rfl

theorem liftRequest_supported (S : F.MergeState price allowance length hp previous P)
    (t : Fin F.count) (left right : Fin (F.occCount t))
    (route : SelectedLinkWalk (F.clusterLinkSystem S.cluster)
      (S.cluster (F.occurrence t left)) (S.cluster (F.occurrence t right)))
    (selected : Finset F.Link) (hroute : route.UsesOnly selected) :
    (S.liftRequest t left right route).UsesOnly (S.selected ∪ selected) := by
  apply liftClusters_supported S.within (S.selected ∪ selected)
  · intro x y h
    exact usesOnly_mono (S.supported x y h) Finset.subset_union_left
  · exact usesOnly_mono hroute Finset.subset_union_right

theorem liftRequest_augmented_bound (S : F.MergeState price allowance length hp previous P)
    (W : ℝ) (hspace : 6*previous ≤ W) (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (t : Fin F.count) (ht : t ∈ bucket) (left right : Fin (F.occCount t))
    (route : SelectedLinkWalk (F.clusterLinkSystem S.cluster)
      (S.cluster (F.occurrence t left)) (S.cluster (F.occurrence t right)))
    (hroute : ∀ e ∈ route.used, e.1 ∈ bucket) :
    cost length (S.liftRequest t left right route) +
      allowance (F.occurrence t left) + allowance (F.occurrence t right) ≤
      2*W + route.cost (F.effectiveLength W length allowance) := by
  apply liftClusters_effective_cost_on S.within length allowance
    (F.BucketActive bucket S.cluster) (2*W)
    (S.diameter_at_active W hspace bucket hallow) route
  refine ⟨⟨t,ht,right,rfl⟩,?_⟩
  intro e he
  exact ⟨⟨e.1,hroute e he,e.2.1,rfl⟩,⟨e.1,hroute e he,e.2.2,rfl⟩⟩

theorem bucket_path_bound (S : F.MergeState price allowance length hp previous P)
    (W gamma : ℝ) (hspace : 6*previous ≤ W) (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (B : F.BucketRouteCertificate S.cluster bucket price allowance length hp W gamma left right)
    (t : Fin F.count) (ht : t ∈ bucket) :
    cost length (S.liftRequest t (left t) (right t) (B.route t ht)) +
      allowance (F.occurrence t (left t)) + allowance (F.occurrence t (right t)) ≤
      pathStretch gamma (Fintype.card C) * W := by
  have h := S.liftRequest_augmented_bound W hspace bucket hallow t ht (left t) (right t)
    (B.route t ht) (fun e he => B.in_bucket e (B.supported t ht e he))
  have he : 2*W + W*bucketStretch gamma (Fintype.card C) =
      pathStretch gamma (Fintype.card C)*W := by
    unfold bucketStretch pathStretch
    ring
  have hc : 2*W + (B.route t ht).cost (F.effectiveLength W length allowance) ≤
      2*W + W*bucketStretch gamma (Fintype.card C) := add_le_add le_rfl (B.cost t ht)
  exact h.trans (hc.trans_eq he)

theorem bucket_weighted_bound (S : F.MergeState price allowance length hp previous P)
    (W gamma : ℝ) (hspace : 6*previous ≤ W) (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (weight : Fin F.count → ℝ) (hweight : ∀ t, 0 ≤ weight t)
    (B : F.WeightedBucketRouteCertificate S.cluster bucket price allowance length hp W gamma left right weight) :
    (∑ t : bucket, weight t.val *
      (cost length (S.liftRequest t.val (left t.val) (right t.val) (B.route t.val t.property)) +
        allowance (F.occurrence t.val (left t.val)) + allowance (F.occurrence t.val (right t.val)))) ≤
      ∑ t ∈ bucket, weight t * (weightedPathStretch gamma (Fintype.card C)*W) := by
  have hsum := Finset.sum_le_sum (fun (t : bucket) (_ : t ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left
      (S.liftRequest_augmented_bound W hspace bucket hallow t.val t.property (left t.val) (right t.val)
        (B.route t.val t.property) (fun e he => B.in_bucket e (B.supported t.val t.property e he)))
      (hweight t.val))
  conv_rhs at hsum => simp only [mul_add,Finset.sum_add_distrib]
  have he : (∑ t : bucket, weight t.val*(2*W)) +
      (∑ t ∈ bucket, weight t*W*weightedBucketStretch gamma (Fintype.card C)) =
      ∑ t ∈ bucket, weight t*(weightedPathStretch gamma (Fintype.card C)*W) := by
    erw [Finset.sum_coe_sort bucket (fun t => weight t*(2*W))]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    unfold weightedBucketStretch weightedPathStretch
    ring
  exact hsum.trans ((add_le_add le_rfl B.cost).trans_eq he)

end MergeState
end TreeFamily
end BuyAtBulkTight.Spanner
