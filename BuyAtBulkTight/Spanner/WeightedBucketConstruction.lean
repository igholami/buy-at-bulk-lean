import BuyAtBulkTight.Spanner.CoverWeightedAssembly
import BuyAtBulkTight.Spanner.BallWeighted

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace TreeFamily
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}

set_option backward.isDefEq.respectTransparency false in
def assembleWeightedBucket (bucket : Finset (Fin F.count)) (price allowance : C → ℝ)
    (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c) (W gamma : ℝ) (hg : 1 < gamma)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) (weight : Fin F.count → ℝ) :
    let P := F.activityBucketCover cluster bucket price hp gamma hg
    (R : ∀ i : Fin P.balls.length, F.BallRoutes cluster price hp (P.entry i).2 left right) →
    (∀ i : Fin P.balls.length,
      (∑ t : {t // t ∈ (P.entry i).2.removed},
        weight t.val * ((R i).route t.val t.property).cost (F.effectiveLength W length allowance)) ≤
      (∑ t ∈ (P.entry i).2.removed, weight t) * W * weightedBucketStretch gamma (Fintype.card K)) →
    F.WeightedBucketRouteCertificate cluster bucket price allowance length hp W gamma left right weight := by
  dsimp only
  intro R local_bound
  let P := F.activityBucketCover cluster bucket price hp gamma hg
  refine {
    selected := P.routedSelected price hp left right R
    in_bucket := P.routed_in_trees price hp left right R
    route := P.routedRoute price hp left right R
    supported := P.routed_supported price hp left right R
    buying := (P.routed_buying price hp left right R).trans
      (F.activityBucketCover_budget cluster bucket price hp gamma hg)
    cost := ?_ }
  have h := P.weighted_cost_le price hp left right R weight
    (F.effectiveLength W length allowance) (W * weightedBucketStretch gamma (Fintype.card K))
    (fun i => (local_bound i).trans_eq (by rw [← Finset.sum_mul]; ring))
  simpa only [mul_assoc,initialCoverState] using h

#print axioms assembleWeightedBucket

set_option backward.isDefEq.respectTransparency false in
def weightedBucketRouteCertificate (bucket : Finset (Fin F.count)) (price allowance : C → ℝ)
    (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c) (W gamma : ℝ)
    (hW : 0 ≤ W) (hg : 1 < gamma)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (weight : Fin F.count → ℝ) (hw : ∀ t, 0 ≤ weight t)
    (full : ∀ e : F.Link, e.1 ∈ bucket → F.effectiveLength W length allowance e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ bucket →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → F.effectiveLength W length allowance e ≤ 4*W) :
    F.WeightedBucketRouteCertificate cluster bucket price allowance length hp W gamma left right weight := by
  let P := F.activityBucketCover cluster bucket price hp gamma hg
  let R := fun i : Fin P.balls.length => (P.entry i).2.weightedRoutes price hp left right weight (fun t _ => hw t)
  apply assembleWeightedBucket bucket price allowance length hp W gamma hg left right weight R
  intro i
  have hsub : (P.entry i).1.trees ⊆ bucket := P.ball_trees_subset _ (P.entry_mem i)
  have hlocal := (P.entry i).2.weightedRoutes_cost_le price hp left right weight (fun t _ => hw t)
    (F.effectiveLength W length allowance) W hW
    (fun e he => full e (hsub he)) (fun e he hs => strict e (hsub he) hs)
  have hdepth := (P.entry i).2.outer_radius
  simp only [Nat.cast_add,Nat.cast_one] at hdepth
  have hnonneg : 0 ≤ (∑ t ∈ (P.entry i).2.removed, weight t) * W :=
    mul_nonneg (Finset.sum_nonneg (fun t _ => hw t)) hW
  exact hlocal.trans (mul_le_mul_of_nonneg_left (by
    dsimp only [weightedBucketStretch]
    linarith) hnonneg)

#print axioms weightedBucketRouteCertificate

end TreeFamily
end
end BuyAtBulkTight.Spanner
