import BuyAtBulkTight.Spanner.WeightedPartialRouting
import BuyAtBulkTight.Spanner.ZeroBucket

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] {F : TreeFamily C}
  {price allowance : C → ℝ} {length : F.Link → ℝ}
  {hp : ∀ c, 0 ≤ price c} {P previous : ℝ}
  {S : F.MergeState price allowance length hp previous P} {levels : List ℝ}

structure RunWeightedResult (run : F.MergeRun price allowance length hp P S levels)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) (gamma : ℝ)
    (weight : Fin F.count → ℝ) where
  routing : PartialRequestRouting F levels left right
  included : S.selected ⊆ routing.selected
  buying : (∑ e ∈ routing.selected, F.bottleneck price e) ≤
    P - run.finalPotential + gamma * run.totalActivity
  stretch : routing.weightedCost length allowance weight ≤
    PartialRequestRouting.targetSum F levels (weightedPathStretch gamma (Fintype.card C)) weight
  zero_length : ∀ t ht, F.label t = 0 → routing.augmented length allowance t ht ≤ 0

theorem run_weighted_result_exists
    (run : F.MergeRun price allowance length hp P S levels)
    (gamma : ℝ) (left right : (t : Fin F.count) → Fin (F.occCount t))
    (weight : Fin F.count → ℝ) (hweight : ∀ t, 0 ≤ weight t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (hnodup : levels.Nodup)
    (provider : ∀ (cluster : C → C) (W : ℝ), 0 ≤ W → Nonempty
      (F.WeightedBucketRouteCertificate cluster (F.lengthBucket W) price allowance length hp W gamma left right weight)) :
    Nonempty (RunWeightedResult run left right gamma weight) := by
  classical
  induction run with
  | nil S =>
    refine ⟨⟨⟨S.selected, (fun t ht => False.elim (List.not_mem_nil ht)), ?_⟩,
      Finset.Subset.refl _, ?_, ?_, ?_⟩⟩
    · intro t ht
      exact False.elim (List.not_mem_nil ht)
    · simpa [MergeRun.finalPotential, MergeRun.totalActivity] using S.buying_bound
    · simp [PartialRequestRouting.weightedCost, PartialRequestRouting.partialValue,
        PartialRequestRouting.targetSum]
    · intro t ht
      exact False.elim (List.not_mem_nil ht)
  | @step previous S levels W hW hspace next included activity computed decrease rest ih =>
    obtain ⟨B⟩ := provider S.cluster W hW
    obtain ⟨tail⟩ := ih (List.nodup_cons.mp hnodup).2
    let R := tail.routing.prepend S (included.trans tail.included) B.selected B.route B.supported
    refine ⟨⟨R, (included.trans tail.included).trans Finset.subset_union_left, ?_, ?_, ?_⟩⟩
    · have hu := F.buying_union_le (price := price) tail.routing.selected B.selected
      have hb := B.buying
      rw [← computed] at hb
      have ht := tail.buying
      change (∑ e ∈ tail.routing.selected ∪ B.selected, F.bottleneck price e) ≤
        P - rest.finalPotential + gamma * (activity + rest.totalActivity)
      linarith
    · have hnot := (List.nodup_cons.mp hnodup).1
      rw [PartialRequestRouting.targetSum_cons W hnot]
      change R.weightedCost length allowance weight ≤ _
      rw [PartialRequestRouting.weightedCost_prepend S tail.routing
        (included.trans tail.included) B.selected B.route B.supported hnot]
      exact add_le_add (S.bucket_weighted_bound W gamma hspace (F.lengthBucket W)
        (fun t ht x => by simpa only [(F.mem_lengthBucket t W).mp ht] using hallow t x)
        left right weight hweight B) tail.stretch
    · intro t ht hz
      change cost length (if he : F.label t = W then
          S.liftRequest t (left t) (right t) (B.route t ((F.mem_lengthBucket t W).mpr he))
        else tail.routing.route t ((List.mem_cons.mp ht).resolve_left he)) +
        allowance (F.occurrence t (left t)) + allowance (F.occurrence t (right t)) ≤ 0
      split
      · rename_i he
        exact S.liftRequest_zero_bound W (he.symm.trans hz) hspace hallow hlink
          t ((F.mem_lengthBucket t W).mpr he) (left t) (right t) (B.route t _)
          (fun e he => B.in_bucket e (B.supported t _ e he))
      · exact tail.zero_length t _ hz

theorem weighted_spanner_from_bucket_routing (F : TreeFamily C)
    (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6*F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (weight : Fin F.count → ℝ) (hweight : ∀ t, 0 ≤ weight t)
    (provider : ∀ (cluster : C → C) (W : ℝ), 0 ≤ W → Nonempty
      (F.WeightedBucketRouteCertificate cluster (F.lengthBucket W) price allowance length hp W gamma left right weight)) :
    Nonempty (F.WeightedPathSpannerCertificate price allowance length gamma left right weight) := by
  classical
  obtain ⟨run,ha,_⟩ := F.fullMergeRun_exists price allowance length hp hlabel hspacing hallow hlink
  obtain ⟨result⟩ := run_weighted_result_exists run gamma left right weight hweight hallow hlink
    F.lengthLevels_nodup provider
  refine ⟨{ selected := result.routing.selected
            route := fun t => result.routing.route t (F.label_mem_lengthLevels t)
            supported := fun t => result.routing.supported t (F.label_mem_lengthLevels t)
            buying_bound := ?_
            length_bound := ?_
            zero_length := ?_ }⟩
  · have hb := result.buying
    have hf := run.finalPotential_nonneg
    have hm := mul_le_mul_of_nonneg_left ha hgamma
    change (∑ e ∈ result.routing.selected, F.bottleneck price e) ≤ _
    nlinarith
  · have hs := result.stretch
    simpa [PartialRequestRouting.weightedCost, PartialRequestRouting.partialValue,
      PartialRequestRouting.augmented, PartialRequestRouting.targetSum,
      RequestRouting.augmentedLength, F.label_mem_lengthLevels] using hs
  · intro t ht
    exact result.zero_length t (F.label_mem_lengthLevels t) ht

end TreeFamily
end BuyAtBulkTight.Spanner
