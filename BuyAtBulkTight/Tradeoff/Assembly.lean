import BuyAtBulkTight.Spanner.PartialRouting
import BuyAtBulkTight.Tradeoff.BucketSpec
import BuyAtBulkTight.Tradeoff.Specification

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] {F : TreeFamily C}
  {price allowance : C → ℝ} {length : F.Link → ℝ}
  {hp : ∀ c, 0 ≤ price c} {P previous : ℝ}
  {S : F.MergeState price allowance length hp previous P} {levels : List ℝ}

theorem MergeState.tradeoff_bucket_path_bound
    (S : F.MergeState price allowance length hp previous P)
    (W gamma : ℝ) (hspace : 6*previous ≤ W) (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (B : F.TradeoffBucketRouteCertificate S.cluster bucket price allowance length hp W gamma left right)
    (t : Fin F.count) (ht : t ∈ bucket) :
    cost length (S.liftRequest t (left t) (right t) (B.route t ht)) +
      allowance (F.occurrence t (left t)) + allowance (F.occurrence t (right t)) ≤
      tradeoffStretch gamma (Fintype.card C)*W := by
  have h := S.liftRequest_augmented_bound W hspace bucket hallow t ht (left t) (right t)
    (B.route t ht) (fun e he => B.in_bucket e (B.supported t ht e he))
  have he : 2*W + W*tradeoffBucketStretch gamma (Fintype.card C) =
      tradeoffStretch gamma (Fintype.card C)*W := by
    unfold tradeoffBucketStretch tradeoffStretch
    ring
  exact h.trans ((add_le_add le_rfl (B.cost t ht)).trans_eq he)

structure RunTradeoffResult (run : F.MergeRun price allowance length hp P S levels)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) (gamma : ℝ) where
  routing : PartialRequestRouting F levels left right
  included : S.selected ⊆ routing.selected
  buying : (∑ e ∈ routing.selected, F.bottleneck price e) ≤
    P - run.finalPotential + gamma^3 * run.totalActivity
  stretch : ∀ t ht, routing.augmented length allowance t ht ≤
    tradeoffStretch gamma (Fintype.card C) * F.label t

theorem run_tradeoff_result_exists
    (run : F.MergeRun price allowance length hp P S levels)
    (gamma : ℝ) (left right : (t : Fin F.count) → Fin (F.occCount t))
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (provider : ∀ (cluster : C → C) (W : ℝ), 0 ≤ W → Nonempty
      (F.TradeoffBucketRouteCertificate cluster (F.lengthBucket W) price allowance length hp W gamma left right)) :
    Nonempty (RunTradeoffResult run left right gamma) := by
  classical
  induction run with
  | nil S =>
    refine ⟨⟨⟨S.selected, (fun t ht => False.elim (List.not_mem_nil ht)), ?_⟩,
      Finset.Subset.refl _, ?_, ?_⟩⟩
    · intro t ht
      exact False.elim (List.not_mem_nil ht)
    · simpa [MergeRun.finalPotential, MergeRun.totalActivity] using S.buying_bound
    · intro t ht
      exact False.elim (List.not_mem_nil ht)
  | @step previous S levels W hW hspace next included activity computed decrease rest ih =>
    obtain ⟨B⟩ := provider S.cluster W hW
    obtain ⟨tail⟩ := ih
    let R := tail.routing.prepend S (included.trans tail.included) B.selected B.route B.supported
    refine ⟨⟨R, (included.trans tail.included).trans Finset.subset_union_left, ?_, ?_⟩⟩
    · have hu := F.buying_union_le (price := price) tail.routing.selected B.selected
      have hb := B.buying
      rw [← computed] at hb
      have ht := tail.buying
      change (∑ e ∈ tail.routing.selected ∪ B.selected, F.bottleneck price e) ≤
        P - rest.finalPotential + gamma^3 * (activity + rest.totalActivity)
      linarith
    · intro t ht
      change cost length (if he : F.label t = W then
          S.liftRequest t (left t) (right t) (B.route t ((F.mem_lengthBucket t W).mpr he))
        else tail.routing.route t ((List.mem_cons.mp ht).resolve_left he)) +
        allowance (F.occurrence t (left t)) + allowance (F.occurrence t (right t)) ≤ _
      split
      · rename_i he
        conv_rhs => rw [he]
        exact S.tradeoff_bucket_path_bound W gamma hspace (F.lengthBucket W)
          (fun s hs x => by simpa only [(F.mem_lengthBucket s W).mp hs] using hallow s x)
          left right B t ((F.mem_lengthBucket t W).mpr he)
      · exact tail.stretch t _

theorem tradeoff_spanner_from_bucket_routing (F : TreeFamily C)
    (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6*F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (provider : ∀ (cluster : C → C) (W : ℝ), 0 ≤ W → Nonempty
      (F.TradeoffBucketRouteCertificate cluster (F.lengthBucket W) price allowance length hp W gamma left right)) :
    Nonempty (F.TradeoffSpannerCertificate price allowance length gamma left right) := by
  classical
  obtain ⟨run,ha,_⟩ := F.fullMergeRun_exists price allowance length hp hlabel hspacing hallow hlink
  obtain ⟨result⟩ := run_tradeoff_result_exists run gamma left right hallow provider
  refine ⟨{ selected := result.routing.selected
            route := fun t => result.routing.route t (F.label_mem_lengthLevels t)
            supported := fun t => result.routing.supported t (F.label_mem_lengthLevels t)
            buying_bound := ?_
            length_bound := ?_ }⟩
  · have hb := result.buying
    have hf := run.finalPotential_nonneg
    have hm := mul_le_mul_of_nonneg_left ha (pow_nonneg hgamma 3)
    change (∑ e ∈ result.routing.selected, F.bottleneck price e) ≤ _
    nlinarith
  · intro t
    exact result.stretch t (F.label_mem_lengthLevels t)

end TreeFamily
end BuyAtBulkTight.Spanner
