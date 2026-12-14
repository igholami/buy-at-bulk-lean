import BuyAtBulkTight.Tradeoff.Assembly
import BuyAtBulkTight.Tradeoff.BatchBucketRouting

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner.TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] (F : TreeFamily C)

theorem tradeoff_spanner_exists (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6*F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (gamma : ℝ) (hgamma : 1 < gamma)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) :
    Nonempty (F.TradeoffSpannerCertificate price allowance length gamma left right) := by
  apply F.tradeoff_spanner_from_bucket_routing price allowance length hp hlabel hspacing
    hallow hlink gamma (by linarith) left right
  intro cluster W hW
  refine ⟨F.tradeoffBucketRouteCertificate cluster (F.lengthBucket W)
    price allowance length hp W gamma hW hgamma left right ?_⟩
  intro e he
  have h := hlink e
  rw [(F.mem_lengthBucket e.1 W).mp he] at h
  unfold effectiveLength
  linarith

#print axioms tradeoff_spanner_exists

end BuyAtBulkTight.Spanner.TreeFamily
