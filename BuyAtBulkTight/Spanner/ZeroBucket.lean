import BuyAtBulkTight.Spanner.BucketLifting

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open SelectedLinkWalk
namespace TreeFamily.MergeState
variable {C : Type} [Fintype C] [DecidableEq C] {F : TreeFamily C}
  {price allowance : C → ℝ} {length : F.Link → ℝ}
  {hp : ∀ c, 0 ≤ price c} {previous P : ℝ}

theorem liftRequest_zero_bound (S : F.MergeState price allowance length hp previous P)
    (W : ℝ) (hW : W = 0) (hspace : 6*previous ≤ W)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (t : Fin F.count) (ht : t ∈ F.lengthBucket W) (left right : Fin (F.occCount t))
    (route : SelectedLinkWalk (F.clusterLinkSystem S.cluster)
      (S.cluster (F.occurrence t left)) (S.cluster (F.occurrence t right)))
    (hroute : ∀ e ∈ route.used, e.1 ∈ F.lengthBucket W) :
    cost length (S.liftRequest t left right route) +
      allowance (F.occurrence t left) + allowance (F.occurrence t right) ≤ 0 := by
  have h := S.liftRequest_augmented_bound W hspace (F.lengthBucket W)
    (fun s hs x => by simpa only [(F.mem_lengthBucket s W).mp hs] using hallow s x)
    t ht left right route hroute
  have hc := cost_le_uniform (F.effectiveLength W length allowance) 0 route (by
    intro e he
    have hb := hlink e
    rw [(F.mem_lengthBucket e.1 W).mp (hroute e he),hW] at hb
    unfold effectiveLength
    rw [hW]
    linarith)
  rw [hW] at h hc
  simp only [mul_zero,zero_add] at h hc
  exact h.trans hc

end TreeFamily.MergeState
end BuyAtBulkTight.Spanner
