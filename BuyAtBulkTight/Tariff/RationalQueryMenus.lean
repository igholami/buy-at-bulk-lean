import BuyAtBulkTight.Tariff.RationalMenuRepresentation

/-! The explicit query menus have rational nonnegative coefficients. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.OrderedDemands
open scoped BigOperators
variable {h : ℕ} (d : OrderedDemands h)

theorem rational_subadditive_menu_exists {c : ℕ} (hh : 0 < h) (hc : 0 < c)
    (rational : ∀ i < h, IsRational (d.value i))
    {C : ℝ → ℝ} (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (demandPrefix d.value h)))
    (subadditive : SubadditiveOn (demandPrefix d.value h) C)
    (oracle : RationalValueOracle (demandPrefix d.value h) C) :
    ∃ M : RationalIndexedMenu, M.count ≤ h * (c+1) ∧
      ∀ S : Finset ℕ, S ⊆ Finset.range h →
        C (∑ i ∈ S, d.value i) ≤ M.value (∑ i ∈ S, d.value i) ∧
        M.value (∑ i ∈ S, d.value i) ≤ (2+1/(c:ℝ)) * C (∑ i ∈ S, d.value i) := by
  classical
  let Q := d.querySet c
  have positive : ∀ t ∈ Q, 0 < t := fun _ ht => d.querySet_pos ht
  have bounded : ∀ t ∈ Q, t ≤ demandPrefix d.value h := fun _ ht => d.querySet_le_total hc ht
  have points : ∀ t ∈ Q, IsRational t := fun _ ht => d.querySet_rational rational ht
  have values : ∀ t ∈ Q, IsRational (C t) :=
    fun t ht => oracle.at (points t ht) (positive t ht).le (bounded t ht)
  letI : Nonempty {t : ℝ // t ∈ Q} := ⟨⟨demandPrefix d.value h,d.total_mem_querySet hc hh⟩⟩
  let M := subadditiveQueryMenu Q positive bounded h0 mono
  have hM := subadditiveQueryMenu_rational Q positive bounded h0 mono points values
  refine ⟨RationalIndexedMenu.ofFinite M hM,?_,?_⟩
  · change Fintype.card {t : ℝ // t ∈ Q} ≤ _
    simpa only [Fintype.card_coe] using d.querySet_card c
  · intro S hS
    have hu := d.subset_nonneg S hS
    have huD := d.subset_le_total S hS
    rw [RationalIndexedMenu.ofFinite_value M hM hu]
    refine ⟨subadditiveQueryMenu_dominates Q positive bounded h0 mono subadditive hu huD,?_⟩
    by_cases hu0 : (∑ i ∈ S, d.value i) = 0
    · simp [hu0,h0]
    · obtain ⟨t,ht,_,htu,hut⟩ := d.querySet_covers hc S hS (lt_of_le_of_ne hu (Ne.symm hu0))
      exact subadditiveQueryMenu_approx Q positive bounded h0 mono hu huD ⟨t,ht,htu,hut⟩

theorem rational_concave_menu_exists {c : ℕ} (hh : 0 < h) (hc : 0 < c)
    (rational : ∀ i < h, IsRational (d.value i)) {C : ℝ → ℝ} (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (demandPrefix d.value h)))
    (concave : ConcaveOn ℝ (Set.Icc 0 (demandPrefix d.value h)) C)
    (oracle : RationalValueOracle (demandPrefix d.value h) C) :
    ∃ M : RationalIndexedMenu, M.count ≤ h * (c+1) + 1 ∧
      ∀ S : Finset ℕ, S ⊆ Finset.range h →
        C (∑ i ∈ S, d.value i) ≤ M.value (∑ i ∈ S, d.value i) ∧
        M.value (∑ i ∈ S, d.value i) ≤ (1+1/(c:ℝ)) * C (∑ i ∈ S, d.value i) := by
  classical
  let Q := d.querySet c
  let knots := insert (0:ℝ) Q
  have total_mem : demandPrefix d.value h ∈ Q := d.total_mem_querySet hc hh
  have total_pos : 0 < demandPrefix d.value h := d.querySet_pos total_mem
  have zero_mem : (0:ℝ) ∈ knots := Finset.mem_insert_self _ _
  have total_knots : demandPrefix d.value h ∈ knots := Finset.mem_insert_of_mem total_mem
  have bounds : ∀ t ∈ knots, 0 ≤ t ∧ t ≤ demandPrefix d.value h := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl,total_pos.le⟩
    · exact ⟨(d.querySet_pos ht).le,d.querySet_le_total hc ht⟩
  have points : ∀ t ∈ knots, IsRational t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact IsRational.zero
    · exact d.querySet_rational rational ht
  have values : ∀ t ∈ knots, IsRational (C t) :=
    fun t ht => oracle.at (points t ht) (bounds t ht).1 (bounds t ht).2
  letI : Nonempty (AdjacentKnots knots) := AdjacentKnots.nonempty zero_mem total_knots total_pos
  let I := segmentMenu knots bounds h0 mono concave
  have hI := segmentMenu_rational knots bounds h0 mono concave points values
  have scale_nonneg : 0 ≤ 1+1/(c:ℝ) := by positivity
  let M := I.scale (1+1/(c:ℝ)) scale_nonneg
  have hM := FiniteMenu.rational_scale I hI (1+1/(c:ℝ)) scale_nonneg
    (IsRational.one.add (IsRational.one.div (IsRational.natCast c)))
  refine ⟨RationalIndexedMenu.ofFinite M hM,?_,?_⟩
  · change Fintype.card (AdjacentKnots knots) ≤ _
    exact (AdjacentKnots.card_le knots).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (d.querySet_card c) 1))
  · intro S hS
    have hu := d.subset_nonneg S hS
    have huD := d.subset_le_total S hS
    rw [RationalIndexedMenu.ofFinite_value M hM hu]
    change C _ ≤ (I.scale _ scale_nonneg).value _ ∧ _
    rw [I.scale_value _ scale_nonneg hu]
    refine ⟨?_,mul_le_mul_of_nonneg_left
      (segmentMenu_le knots bounds h0 mono concave zero_mem total_knots hu huD) scale_nonneg⟩
    by_cases hu0 : (∑ i ∈ S, d.value i) = 0
    · simp [hu0,h0]
    · obtain ⟨t,ht,ht0,htu,hut⟩ := d.querySet_covers hc S hS (lt_of_le_of_ne hu (Ne.symm hu0))
      exact tariff_le_segmentMenu knots bounds h0 mono concave (by positivity) hu huD
        ⟨t,Finset.mem_insert_of_mem ht,ht0,htu,hut⟩

end BuyAtBulkTight.Tariff.OrderedDemands
