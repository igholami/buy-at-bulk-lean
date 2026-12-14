import BuyAtBulkTight.Spanner.TreeStarMerges

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators NNReal
open TreeFamily
variable {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]

def mergeMap (leaves : Finset K) (center : K → K) (c : K) : K :=
  if c ∈ leaves then center c else c

theorem mergeMap_not_leaf (leaves : Finset K) (center : K → K)
    (hsep : ∀ c ∈ leaves, center c ∉ leaves) (c : K) :
    mergeMap leaves center c ∉ leaves := by
  by_cases hc : c ∈ leaves
  · simpa only [mergeMap,ite_eq_left hc] using hsep c hc
  · simpa only [mergeMap,ite_eq_right hc] using hc

theorem mergeMap_idempotent (leaves : Finset K) (center : K → K)
    (hsep : ∀ c ∈ leaves, center c ∉ leaves) :
    ∀ c, mergeMap leaves center (mergeMap leaves center c) = mergeMap leaves center c := by
  intro c
  exact ite_eq_right (mergeMap_not_leaf leaves center hsep c)

theorem point_price_le_maximum (cluster : C → K) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (x : C) :
    priceNN price hp x ≤ clusterMaximum cluster price hp (cluster x) :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)

theorem merged_maximum_leaf_zero (cluster : C → K) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (leaves : Finset K) (center : K → K)
    (hsep : ∀ c ∈ leaves, center c ∉ leaves) (c : K) (hc : c ∈ leaves) :
    clusterMaximum (mergeMap leaves center ∘ cluster) price hp c = 0 := by
  have he : Finset.univ.filter (fun x : C => mergeMap leaves center (cluster x) = c) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    exact mergeMap_not_leaf leaves center hsep (cluster x) (hh.symm ▸ hc)
  simp only [clusterMaximum,Function.comp_apply,he,Finset.sup_empty]
  rfl

theorem old_maximum_le_merged (cluster : C → K) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (leaves : Finset K) (center : K → K)
    (c : K) (hc : c ∉ leaves) (k : K)
    (hk : k ∈ insert c (starLeaves leaves center c)) :
    clusterMaximum cluster price hp k ≤
      clusterMaximum (mergeMap leaves center ∘ cluster) price hp c := by
  apply Finset.sup_le
  intro x hx
  have hxk := (Finset.mem_filter.mp hx).2
  apply Finset.le_sup
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simp only [Function.comp_apply,hxk]
  rcases Finset.mem_insert.mp hk with he | hk
  · simp only [he,mergeMap,ite_eq_right hc]
  · obtain ⟨hkl,hcenter⟩ := Finset.mem_filter.mp hk
    simp only [mergeMap,ite_eq_left hkl,hcenter]

/-- The numerical star maximum is exactly the maximum in the actual
merged cluster, including empty old cluster labels. -/
theorem merged_maximum_eq_star (cluster : C → K) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (leaves : Finset K) (center : K → K)
    (c : K) (hc : c ∉ leaves) :
    (clusterMaximum (mergeMap leaves center ∘ cluster) price hp c : ℝ) =
      starMaximum (starLeaves leaves center c) c (fun k => clusterMaximum cluster price hp k) := by
  let bound := starMaximum (starLeaves leaves center c) c
    (fun k => (clusterMaximum cluster price hp k : ℝ))
  have hb : 0 ≤ bound := by
    apply (clusterMaximum cluster price hp c).property.trans
    exact Finset.le_sup' (fun k => (clusterMaximum cluster price hp k : ℝ))
      (Finset.mem_insert_self c (starLeaves leaves center c))
  apply le_antisymm
  · suffices hh : clusterMaximum (mergeMap leaves center ∘ cluster) price hp c ≤
        (⟨bound,hb⟩ : ℝ≥0) from hh
    apply Finset.sup_le
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    have hk : cluster x ∈ insert c (starLeaves leaves center c) := by
      by_cases hl : cluster x ∈ leaves
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_filter.mpr
        exact ⟨hl,by simpa only [Function.comp_apply,mergeMap,ite_eq_left hl] using he⟩
      · apply Finset.mem_insert.mpr
        exact Or.inl (by simpa only [Function.comp_apply,mergeMap,ite_eq_right hl] using he)
    have hpoint : (priceNN price hp x : ℝ) ≤ clusterMaximum cluster price hp (cluster x) :=
      point_price_le_maximum cluster price hp x
    exact hpoint.trans (Finset.le_sup'
      (fun k => (clusterMaximum cluster price hp k : ℝ)) hk)
  · obtain ⟨k,hk,he⟩ := starMaximum_attained (starLeaves leaves center c) c
      (fun k => (clusterMaximum cluster price hp k : ℝ))
    rw [he]
    exact old_maximum_le_merged cluster price hp leaves center c hc k hk

theorem actual_merged_potential (cluster : C → K) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (leaves : Finset K) (center : K → K)
    (hsep : ∀ c ∈ leaves, center c ∉ leaves) :
    (∑ c, (clusterMaximum (mergeMap leaves center ∘ cluster) price hp c : ℝ)) =
      mergedPotential leaves center (fun c => clusterMaximum cluster price hp c) := by
  calc
    _ = ∑ c ∈ leavesᶜ,
        (clusterMaximum (mergeMap leaves center ∘ cluster) price hp c : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c hc hnot
      have hl : c ∈ leaves := by simpa only [Finset.mem_compl,not_not] using hnot
      rw [merged_maximum_leaf_zero cluster price hp leaves center hsep c hl]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      exact merged_maximum_eq_star cluster price hp leaves center c (Finset.mem_compl.mp hc)

end BuyAtBulkTight.Spanner
