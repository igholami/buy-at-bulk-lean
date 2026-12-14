import BuyAtBulkTight.Tariff.RationalQueryMenus

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

theorem rational_concave_menu_for_demands {h c : ℕ} (hh : 0 < h) (hc : 0 < c)
    (demand : Fin h → ℚ) (positive : ∀ i, 0 < demand i) {C : ℝ → ℝ} (zero : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (∑ i, (demand i : ℝ))))
    (concave : ConcaveOn ℝ (Set.Icc 0 (∑ i, (demand i : ℝ))) C)
    (oracle : RationalValueOracle (∑ i, (demand i : ℝ)) C) :
    ∃ M : RationalIndexedMenu, M.count ≤ h*(c+1)+1 ∧
      ∀ S : Finset (Fin h), C (∑ i ∈ S, (demand i : ℝ)) ≤ M.value (∑ i ∈ S, (demand i : ℝ)) ∧
        M.value (∑ i ∈ S, (demand i : ℝ)) ≤ (1+1/(c:ℝ))*C (∑ i ∈ S, (demand i : ℝ)) := by
  have hd : ∀ i, (0:ℝ) < (demand i : ℝ) := fun i => by exact_mod_cast positive i
  let d := orderedDemands (fun i => (demand i : ℝ)) hd
  have mt : MonotoneOn C (Set.Icc 0 (demandPrefix d.value h)) := by
    simpa only [d,orderedDemands.total] using mono
  have ct : ConcaveOn ℝ (Set.Icc 0 (demandPrefix d.value h)) C := by
    simpa only [d,orderedDemands.total] using concave
  have ot : RationalValueOracle (demandPrefix d.value h) C := by
    simpa only [d,orderedDemands.total] using oracle
  obtain ⟨M,size,bound⟩ := d.rational_concave_menu_exists hh hc
    (orderedDemands_rational demand hd) zero mt ct ot
  refine ⟨M,size,?_⟩
  intro S
  have b := bound (orderedDemands.subset (fun i => (demand i : ℝ)) S)
    (orderedDemands.subset_range (fun i => (demand i : ℝ)) S)
  simpa only [d,orderedDemands.subset_load] using b

theorem rational_subadditive_menu_for_demands {h c : ℕ} (hh : 0 < h) (hc : 0 < c)
    (demand : Fin h → ℚ) (positive : ∀ i, 0 < demand i) {C : ℝ → ℝ} (zero : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (∑ i, (demand i : ℝ))))
    (subadditive : SubadditiveOn (∑ i, (demand i : ℝ)) C)
    (oracle : RationalValueOracle (∑ i, (demand i : ℝ)) C) :
    ∃ M : RationalIndexedMenu, M.count ≤ h*(c+1) ∧
      ∀ S : Finset (Fin h), C (∑ i ∈ S, (demand i : ℝ)) ≤ M.value (∑ i ∈ S, (demand i : ℝ)) ∧
        M.value (∑ i ∈ S, (demand i : ℝ)) ≤ (2+1/(c:ℝ))*C (∑ i ∈ S, (demand i : ℝ)) := by
  have hd : ∀ i, (0:ℝ) < (demand i : ℝ) := fun i => by exact_mod_cast positive i
  let d := orderedDemands (fun i => (demand i : ℝ)) hd
  have mt : MonotoneOn C (Set.Icc 0 (demandPrefix d.value h)) := by
    simpa only [d,orderedDemands.total] using mono
  have st : SubadditiveOn (demandPrefix d.value h) C := by
    simpa only [d,orderedDemands.total] using subadditive
  have ot : RationalValueOracle (demandPrefix d.value h) C := by
    simpa only [d,orderedDemands.total] using oracle
  obtain ⟨M,size,bound⟩ := d.rational_subadditive_menu_exists hh hc
    (orderedDemands_rational demand hd) zero mt st ot
  refine ⟨M,size,?_⟩
  intro S
  have b := bound (orderedDemands.subset (fun i => (demand i : ℝ)) S)
    (orderedDemands.subset_range (fun i => (demand i : ℝ)) S)
  simpa only [d,orderedDemands.subset_load] using b

end BuyAtBulkTight.Tariff
