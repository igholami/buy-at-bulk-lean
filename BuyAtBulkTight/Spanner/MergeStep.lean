import BuyAtBulkTight.Spanner.MergedWalks

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
variable {C : Type} [Fintype C] [DecidableEq C]
namespace TreeFamily
variable {F : TreeFamily C} {price allowance : C → ℝ} {length : F.Link → ℝ}
  {hp : ∀ c, 0 ≤ price c} {previous P : ℝ}

theorem buying_union_le (a b : Finset F.Link) :
    (∑ e ∈ a ∪ b, F.bottleneck price e) ≤
      (∑ e ∈ a, F.bottleneck price e) + ∑ e ∈ b, F.bottleneck price e := by
  have h : (∑ e ∈ a ∪ b, F.bottleneck price e) + (∑ e ∈ a ∩ b, F.bottleneck price e) =
      (∑ e ∈ a, F.bottleneck price e) + ∑ e ∈ b, F.bottleneck price e := Finset.sum_union_inter
  have hnonneg : 0 ≤ ∑ e ∈ a ∩ b, F.bottleneck price e :=
    Finset.sum_nonneg (fun e _ => walkBottleneck_nonneg _ _)
  linarith

noncomputable def advanceWithStars
    (S : F.MergeState price allowance length hp previous P)
    (W : ℝ) (hprevious : 0 ≤ previous) (hspace : 6*previous ≤ W)
    (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (hlink : ∀ e : F.Link, e.1 ∈ bucket →
      length e ≤ 3*W + allowance (F.source e) + allowance (F.target e))
    (leaves : Finset C)
    (hsep : ∀ c ∈ leaves, firstNeighbor (F.candidateOrder bucket S.cluster price hp) c ∉ leaves)
    (R : StarConnections (F.projectedLinks S.cluster) leaves
      (firstNeighbor (F.candidateOrder bucket S.cluster price hp)))
    (hselected : R.selected ⊆ F.candidateLinks bucket S.cluster price hp)
    (hcost : (∑ e ∈ R.selected, F.bottleneck price e) ≤
      potential S.cluster price hp - potential
        (mergeMap leaves (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) ∘ S.cluster) price hp) :
    F.MergeState price allowance length hp W P where
  cluster := mergeMap leaves (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) ∘ S.cluster
  selected := S.selected ∪ R.selected
  within := mergeWithin S.cluster S.within leaves
    (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) R
  supported := mergeWithin_supported S.cluster S.within S.selected S.supported leaves
    (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) R
  self_cost := mergeWithin_self_cost S.cluster S.within length S.self_cost leaves
    (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) R
  allowance_bound := by
    intro x hx
    obtain ⟨y,hy,hne⟩ := hx
    by_cases hold : S.cluster y = S.cluster x
    · have hh := S.allowance_bound x ⟨y,hold,hne⟩
      linarith
    · have hactive := F.distinct_merge_active bucket S.cluster price hp leaves hsep (S.cluster y) (S.cluster x) hold hy
      exact S.allowance_at_active W hprevious hspace bucket hallow x hactive.2
  diameter_bound := by
    intro x y heq hnew
    have hW : 0 ≤ W := by linarith
    by_cases hold : S.cluster x = S.cluster y
    · simp only [mergeWithin,dif_pos hold]
      by_cases hnt : NontrivialAt S.cluster x
      · have hh := S.diameter_bound x y hold hnt
        linarith
      · obtain ⟨z,hz,hne⟩ := hnew
        have hdistinct : S.cluster z ≠ S.cluster x := by
          intro hcl
          exact hnt ⟨z,hcl,hne⟩
        have hactive := F.distinct_merge_active bucket S.cluster price hp leaves hsep (S.cluster z) (S.cluster x) hdistinct hz
        have hh := S.diameter_at_active W hspace bucket hallow x y hold hactive.2
        linarith
    · have hactive := F.distinct_merge_active bucket S.cluster price hp leaves hsep (S.cluster x) (S.cluster y) hold heq
      apply mergeWithin_distinct_bound S.cluster S.within length allowance
        (F.BucketActive bucket S.cluster) W hW
        (S.diameter_at_active W hspace bucket hallow) leaves
        (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) R
      · intro e he
        exact F.candidate_endpoints_active bucket S.cluster price hp e (hselected he)
      · intro e he
        exact hlink e (Finset.mem_filter.mp (hselected he)).2.1
      · exact hold
      · exact hactive.2
  buying_bound := by
    have hu := buying_union_le (price := price) S.selected R.selected
    have hb := S.buying_bound
    linarith

/-- One bucket advances the actual partition and the actual selected-link
network. The diameter invariant is proved using the newly purchased star
links; the potential is recomputed from the merged point fibers. -/
theorem nextMergeState_exists
    (S : F.MergeState price allowance length hp previous P)
    (W : ℝ) (hprevious : 0 ≤ previous) (hspace : 6*previous ≤ W)
    (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (hlink : ∀ e : F.Link, e.1 ∈ bucket →
      length e ≤ 3*W + allowance (F.source e) + allowance (F.target e)) :
    ∃ next : F.MergeState price allowance length hp W P,
      S.selected ⊆ next.selected ∧
      (∑ c, (F.activityNN bucket S.cluster price hp c : ℝ)) ≤
        2 * (potential S.cluster price hp - potential next.cluster price hp) := by
  obtain ⟨leaves,hsep,hactivity,hcost⟩ := F.tree_star_merges bucket S.cluster price hp
  obtain ⟨R,hselected,hbuy⟩ := F.selected_star_connections bucket S.cluster price hp leaves hsep
  have hpot := actual_merged_potential S.cluster price hp leaves
    (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) hsep
  have hprice : (∑ e ∈ R.selected, F.bottleneck price e) ≤
      potential S.cluster price hp - potential
        (mergeMap leaves (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) ∘ S.cluster) price hp := by
    exact hbuy.trans (by simpa only [potential,hpot] using hcost)
  let next := advanceWithStars S W hprevious hspace bucket hallow hlink leaves hsep R hselected hprice
  refine ⟨next,Finset.subset_union_left,?_⟩
  change (∑ c, (F.activityNN bucket S.cluster price hp c : ℝ)) ≤
    2 * (potential S.cluster price hp - potential
      (mergeMap leaves (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) ∘ S.cluster) price hp)
  simpa only [potential,hpot] using hactivity

end TreeFamily
end BuyAtBulkTight.Spanner
