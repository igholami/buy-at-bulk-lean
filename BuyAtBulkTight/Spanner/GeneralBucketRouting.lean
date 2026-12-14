import BuyAtBulkTight.Spanner.BucketConstruction

set_option autoImplicit false

/-! General trees use an origin allowance of 5W and a boundary allowance
of 10W. The constructed cover and routes are the same as in the sharp
path case; no endpoint bottleneck comparison is needed for their cost. -/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators goldenRatio
noncomputable section
attribute [local instance] Classical.propDecidable
namespace TreeFamily
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C) (cluster : C → K)

def generalBucketStretch (gamma : ℝ) (N : ℕ) : ℝ :=
  20*(1+Real.log N/Real.log gamma) + 10*(Real.log N/Real.log φ)

structure GeneralBucketRouteCertificate (bucket : Finset (Fin F.count))
    (price allowance : C → ℝ) (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c)
    (W gamma : ℝ) (left right : (t : Fin F.count) → Fin (F.occCount t)) where
  selected : Finset F.Link
  in_bucket : ∀ e ∈ selected, e.1 ∈ bucket
  route : ∀ t ∈ bucket, SelectedLinkWalk (F.clusterLinkSystem cluster)
    (cluster (F.occurrence t (left t))) (cluster (F.occurrence t (right t)))
  supported : ∀ t ht, (route t ht).UsesOnly selected
  buying : (∑ e ∈ selected, F.bottleneck price e) ≤
    gamma * ∑ c : K, (F.activityNN bucket cluster price hp c : ℝ)
  cost : ∀ t ht, (route t ht).cost (F.effectiveLength W length allowance) ≤
    W * generalBucketStretch gamma (Fintype.card K)

def generalBucketRouteCertificate (bucket : Finset (Fin F.count)) (price allowance : C → ℝ)
    (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c) (W gamma : ℝ)
    (hW : 0 ≤ W) (hg : 1 < gamma)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (full : ∀ e : F.Link, e.1 ∈ bucket → F.effectiveLength W length allowance e ≤ 5*W) :
    F.GeneralBucketRouteCertificate cluster bucket price allowance length hp W gamma left right := by
  let P := F.activityBucketCover cluster bucket price hp gamma hg
  let R := fun i : Fin P.balls.length => (P.entry i).2.goldenRoutes price hp left right
  refine {
    selected := P.routedSelected price hp left right R
    in_bucket := P.routed_in_trees price hp left right R
    route := P.routedRoute price hp left right R
    supported := P.routed_supported price hp left right R
    buying := (P.routed_buying price hp left right R).trans
      (F.activityBucketCover_budget cluster bucket price hp gamma hg)
    cost := ?_ }
  intro t ht
  let i := P.assignedIndex t ht
  have hsub : (P.entry i).1.trees ⊆ bucket := P.ball_trees_subset _ (P.entry_mem i)
  have hlocal := (P.entry i).2.goldenRoutes_cost price hp left right
    (F.effectiveLength W length allowance) (5*W/4) (by positivity)
    (fun e he => (full e (hsub he)).trans (by nlinarith))
    (fun e he _ => (full e (hsub he)).trans_eq (by ring)) t (P.assignedIndex_spec t ht)
  have hlocal' : ((R i).route t (P.assignedIndex_spec t ht)).cost (F.effectiveLength W length allowance) ≤
      W*(20*((((P.entry i).2.radius+1 : ℕ) : ℝ)) + 10*(Real.log (Fintype.card K)/Real.log φ)) :=
    hlocal.trans_eq (by ring)
  have hdepth := (P.entry i).2.outer_radius
  exact hlocal'.trans (mul_le_mul_of_nonneg_left (by
    change 20*(_ : ℝ)+10*(_ : ℝ) ≤ 20*(1+Real.log (Fintype.card K)/Real.log gamma)+10*(_ : ℝ)
    linarith) hW)

#print axioms generalBucketRouteCertificate

end TreeFamily
end
end BuyAtBulkTight.Spanner
