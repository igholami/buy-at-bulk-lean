import BuyAtBulkTight.Tradeoff.BatchBallRoutes
import BuyAtBulkTight.Tradeoff.BucketSpec

set_option autoImplicit false

/-! The tradeoff bucket is produced by the finite ball deletion process and
the actual multi-survivor sweeps. Link identities and endpoint routes are
retained; the buying and length bounds are consequences of this process. -/

namespace BuyAtBulkTight.Spanner.TreeFamily
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C) (cluster : C → K)

def tradeoffBucketRouteCertificate (bucket : Finset (Fin F.count)) (price allowance : C → ℝ)
    (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c) (W g : ℝ)
    (hW : 0 ≤ W) (hg : 1 < g)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (full : ∀ e : F.Link, e.1 ∈ bucket → F.effectiveLength W length allowance e ≤ 5*W) :
    F.TradeoffBucketRouteCertificate cluster bucket price allowance length hp W g left right := by
  let P := F.activityBucketCover cluster bucket price hp g hg
  let R := fun i : Fin P.balls.length => (P.entry i).2.batchRoutes price hp g hg left right
  refine {
    selected := P.batchSelected g price hp left right R
    in_bucket := P.batch_in_trees g price hp left right R
    route := P.batchRoute g price hp left right R
    supported := P.batch_supported g price hp left right R
    buying := ?_
    cost := ?_ }
  · have hb := P.batch_buying g price hp left right R
    have hc := F.activityBucketCover_budget cluster bucket price hp g hg
    exact hb.trans ((mul_le_mul_of_nonneg_left hc (sq_nonneg g)).trans_eq (by ring))
  · intro t ht
    let i := P.assignedIndex t ht
    have hsub : (P.entry i).1.trees ⊆ bucket := P.ball_trees_subset _ (P.entry_mem i)
    have hlocal := (P.entry i).2.batchRoutes_cost price hp g hg left right
      (F.effectiveLength W length allowance) W hW (fun e he => full e (hsub he))
      t (P.assignedIndex_spec t ht)
    have hdepth := (P.entry i).2.outer_radius
    apply hlocal.trans
    apply mul_le_mul_of_nonneg_left _ hW
    dsimp only [tradeoffBucketStretch]
    linarith

#print axioms tradeoffBucketRouteCertificate

end
end BuyAtBulkTight.Spanner.TreeFamily
