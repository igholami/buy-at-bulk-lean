import BuyAtBulkTight.Spanner.WeightedSpannerAssembly
import BuyAtBulkTight.Spanner.WeightedBucketConstruction

set_option autoImplicit false

/-!
# Constructed spanners from local tree-link geometry

This theorem discharges the bucket-provider premise of the assembly module.
Its assumptions are local input properties only: nonnegative point prices,
separated labels, endpoint allowances, and the two link-length estimates.
Every ball, packet computation, merge partition and output route is built.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] (F : TreeFamily C)

theorem weighted_spanner_exists (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6*F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (hshort : ∀ e : F.Link,
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) →
      length e ≤ 2*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (gamma : ℝ) (hgamma : 1 < gamma)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (weight : Fin F.count → ℝ) (hweight : ∀ t, 0 ≤ weight t) :
    Nonempty (F.WeightedPathSpannerCertificate price allowance length gamma left right weight) := by
  apply F.weighted_spanner_from_bucket_routing price allowance length hp hlabel hspacing
    hallow hlink gamma (by linarith) left right weight hweight
  intro cluster W hW
  refine ⟨weightedBucketRouteCertificate (F := F) (cluster := cluster) (F.lengthBucket W)
    price allowance length hp W gamma hW hgamma left right weight hweight ?_ ?_⟩
  · intro e he
    have h := hlink e
    rw [(F.mem_lengthBucket e.1 W).mp he] at h
    unfold effectiveLength
    linarith
  · intro e he hs
    have h := hshort e hs
    rw [(F.mem_lengthBucket e.1 W).mp he] at h
    unfold effectiveLength
    linarith

#print axioms weighted_spanner_exists

end TreeFamily
end BuyAtBulkTight.Spanner
