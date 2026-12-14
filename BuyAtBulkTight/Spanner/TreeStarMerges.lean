import BuyAtBulkTight.Spanner.CandidateProjection

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators NNReal
namespace TreeFamily
variable {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
  (F : TreeFamily C)

noncomputable def candidateLinks (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) : Finset F.Link :=
  Finset.univ.filter (fun e => e.1 ∈ bucket ∧ cluster (F.source e) ≠ cluster (F.target e) ∧
    F.bottleneck price e ≤ F.thresholdNN price hp e)

def clusterEnds (cluster : C → K) (e : F.Link) : K × K :=
  (cluster (F.source e), cluster (F.target e))

noncomputable def clusterMaximum (cluster : C → K) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (c : K) : ℝ≥0 :=
  (Finset.univ.filter (fun v => cluster v = c)).sup (priceNN price hp)

noncomputable def candidateOrder (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) : List (K × K) :=
  CandidateProjection.ordered (F.candidateLinks bucket cluster price hp)
    (F.clusterEnds cluster) (F.thresholdNN price hp)

noncomputable def candidateWeight (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (pair : K × K) : ℝ≥0 :=
  CandidateProjection.weight (F.candidateLinks bucket cluster price hp)
    (F.clusterEnds cluster) (F.thresholdNN price hp) pair

theorem candidate_proper (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) :
    ∀ e ∈ F.candidateLinks bucket cluster price hp,
      (F.clusterEnds cluster e).1 ≠ (F.clusterEnds cluster e).2 := by
  intro e he
  exact (Finset.mem_filter.mp he).2.2.1

theorem candidate_endpoint_bounds (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) :
    ∀ e ∈ F.candidateLinks bucket cluster price hp,
      (F.thresholdNN price hp e : ℝ) ≤ clusterMaximum cluster price hp (F.clusterEnds cluster e).1 ∧
      (F.thresholdNN price hp e : ℝ) ≤ clusterMaximum cluster price hp (F.clusterEnds cluster e).2 := by
  intro e he
  constructor
  · have h : priceNN price hp (F.source e) ≤
        clusterMaximum cluster price hp (F.clusterEnds cluster e).1 :=
      Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    exact (min_le_left _ _).trans (show (priceNN price hp (F.source e) : ℝ) ≤ _ from h)
  · have h : priceNN price hp (F.target e) ≤
        clusterMaximum cluster price hp (F.clusterEnds cluster e).2 :=
      Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    exact (min_le_right _ _).trans (show (priceNN price hp (F.target e) : ℝ) ≤ _ from h)

theorem computed_activity_nonneg (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K) :
    0 ≤ firstActivity (F.candidateOrder bucket cluster price hp)
      (fun p => F.candidateWeight bucket cluster price hp p) c := by
  unfold firstActivity
  split
  · exact le_rfl
  · exact (F.candidateWeight bucket cluster price hp _).property

theorem activity_le_computed (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K) :
    (F.activityNN bucket cluster price hp c : ℝ) ≤
      firstActivity (F.candidateOrder bucket cluster price hp)
        (fun p => F.candidateWeight bucket cluster price hp p) c := by
  let bound : ℝ≥0 := ⟨firstActivity (F.candidateOrder bucket cluster price hp)
    (fun p => F.candidateWeight bucket cluster price hp p) c,
    F.computed_activity_nonneg bucket cluster price hp c⟩
  suffices hh : F.activityNN bucket cluster price hp c ≤ bound from hh
  rw [← F.affordable_activity_eq bucket cluster price hp c]
  apply Finset.sup_le
  intro e he
  obtain ⟨hcross,hcheap⟩ := Finset.mem_filter.mp he
  obtain ⟨ht,hsource,htarget⟩ := (Finset.mem_filter.mp hcross).2
  have hevalid : e ∈ F.candidateLinks bucket cluster price hp := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,ht,?_,hcheap⟩
    intro h
    exact htarget (h.symm.trans hsource)
  exact CandidateProjection.computed_activity_dominates
    (F.candidateLinks bucket cluster price hp) (F.clusterEnds cluster)
    (F.thresholdNN price hp) c e hevalid (Or.inl hsource.symm)

/-- Concrete tree candidates produce disjoint star merges. Both the
half-activity decrease and the purchase bound are derived from the computed
candidate order and the actual cluster maxima. -/
theorem tree_star_merges (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) :
    ∃ leaves : Finset K,
      let order := F.candidateOrder bucket cluster price hp
      let weight := fun p => (F.candidateWeight bucket cluster price hp p : ℝ)
      let maxima := fun c => (clusterMaximum cluster price hp c : ℝ)
      (∀ v ∈ leaves, firstNeighbor order v ∉ leaves) ∧
      (∑ c, (F.activityNN bucket cluster price hp c : ℝ)) ≤
        2 * ((∑ c, maxima c) - mergedPotential leaves (firstNeighbor order) maxima) ∧
      (∑ v ∈ leaves, firstActivity order weight v) ≤
        (∑ c, maxima c) - mergedPotential leaves (firstNeighbor order) maxima := by
  let valid := F.candidateLinks bucket cluster price hp
  let ends := F.clusterEnds cluster
  let weights := F.thresholdNN price hp
  let maxima := fun c => (clusterMaximum cluster price hp c : ℝ)
  let order := F.candidateOrder bucket cluster price hp
  let weight := fun p => (F.candidateWeight bucket cluster price hp p : ℝ)
  have hm : ∀ c, 0 ≤ maxima c := fun c => (clusterMaximum cluster price hp c).property
  obtain ⟨leaves,hsep,hdrop⟩ := CandidateProjection.stars_exist valid ends weights
    (F.candidate_proper bucket cluster price hp) maxima hm
    (F.candidate_endpoint_bounds bucket cluster price hp)
  refine ⟨leaves,hsep,?_,?_⟩
  · exact (Finset.sum_le_sum (fun c _ => F.activity_le_computed bucket cluster price hp c)).trans hdrop
  · have hends := CandidateProjection.weight_endpoint_bounds valid ends weights maxima
      (F.candidate_endpoint_bounds bucket cluster price hp)
    apply selected_stars_drop leaves (firstNeighbor order) maxima
      (firstActivity order weight) hsep
    · intro v hv
      exact (firstActivity_le_endpoints order weight maxima hm hends v).1
    · intro v hv
      exact (firstActivity_le_endpoints order weight maxima hm hends v).2

theorem chosen_tree_link (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (v : K)
    (hne : firstNeighbor (F.candidateOrder bucket cluster price hp) v ≠ v) :
    ∃ e ∈ F.candidateLinks bucket cluster price hp,
      ((cluster (F.source e) = v ∧ cluster (F.target e) =
          firstNeighbor (F.candidateOrder bucket cluster price hp) v) ∨
       (cluster (F.target e) = v ∧ cluster (F.source e) =
          firstNeighbor (F.candidateOrder bucket cluster price hp) v)) ∧
      F.bottleneck price e ≤ firstActivity (F.candidateOrder bucket cluster price hp)
        (fun p => F.candidateWeight bucket cluster price hp p) v := by
  obtain ⟨e,he,hends,hw⟩ := CandidateProjection.chosen_witness
    (F.candidateLinks bucket cluster price hp) (F.clusterEnds cluster)
    (F.thresholdNN price hp) v hne
  refine ⟨e,he,hends,?_⟩
  exact ((Finset.mem_filter.mp he).2.2.2).trans_eq hw

end TreeFamily
end BuyAtBulkTight.Spanner
