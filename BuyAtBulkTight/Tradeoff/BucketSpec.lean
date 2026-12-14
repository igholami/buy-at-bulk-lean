import BuyAtBulkTight.Spanner.BucketConstruction

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner.TreeFamily
open scoped BigOperators
noncomputable section
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C) (cluster : C → K)

def tradeoffBucketStretch (g : ℝ) (N : ℕ) : ℝ := 20+40*(Real.log N/Real.log g)

/-- The local interface retains separate buying and radius parameters:
the ball factor is g, while the multi-survivor buying factor is g cubed. -/
structure TradeoffBucketRouteCertificate (bucket : Finset (Fin F.count))
    (price allowance : C → ℝ) (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c)
    (W g : ℝ) (left right : (t : Fin F.count) → Fin (F.occCount t)) where
  selected : Finset F.Link
  in_bucket : ∀ e ∈ selected, e.1 ∈ bucket
  route : ∀ t ∈ bucket, SelectedLinkWalk (F.clusterLinkSystem cluster)
    (cluster (F.occurrence t (left t))) (cluster (F.occurrence t (right t)))
  supported : ∀ t ht, (route t ht).UsesOnly selected
  buying : (∑ e ∈ selected, F.bottleneck price e) ≤
    g^3 * ∑ c : K, (F.activityNN bucket cluster price hp c : ℝ)
  cost : ∀ t ht, (route t ht).cost (F.effectiveLength W length allowance) ≤
    W * tradeoffBucketStretch g (Fintype.card K)

end
end BuyAtBulkTight.Spanner.TreeFamily
