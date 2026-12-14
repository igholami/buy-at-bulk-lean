import BuyAtBulkTight.Tariff.RealMenuComparison

/-! Oracle-tariff rounding against the optimized benchmark over all real flows. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding
open scoped BigOperators

theorem concave_oracle_optimum_rounding (D : GraphData) (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)
    (C : Fin D.resourceCount → ℝ → ℝ) (zero : ∀ a, C a 0 = 0)
    (mono : ∀ a, MonotoneOn (C a) (Set.Icc 0 (∑ i, demand D i)))
    (concave : ∀ a, ConcaveOn ℝ (Set.Icc 0 (∑ i, demand D i)) (C a))
    (oracle : ∀ a, RationalValueOracle (∑ i, demand D i) (C a)) :
    ∃ menu : Fin D.resourceCount → RationalIndexedMenu,
      (∀ a, (menu a).count ≤ D.requestCount*1025+1) ∧
      ∃ route : D.toInstance.IntegralRouting,
        integralTariffCost D C route ≤ 69*roundingHeight D.requestCount*realTariffValue D C ∧
        ∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
          integralTariffCost D C route ≤ 69*roundingHeight D.requestCount*realTariffPayment D g hg C := by
  have choices := fun a => rational_concave_menu_for_demands hh (by norm_num : 0 < (1024:ℕ))
    D.demand D.demand_pos (zero a) (mono a) (concave a) (oracle a)
  let menu : Fin D.resourceCount → RationalIndexedMenu := fun a => Classical.choose (choices a)
  have sandwich := fun a => (Classical.choose_spec (choices a)).2
  obtain ⟨route,bound⟩ := optimized_menu_sandwich_rounding D seed hseed hh C (1+1/(1024:ℝ)) menu sandwich
  have wide : ∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
      integralTariffCost D C route ≤ 69*roundingHeight D.requestCount*realTariffPayment D g hg C := by
    intro g hg
    have factor : (342/5:ℝ)*(1+1/1024) ≤ 69 := by norm_num
    have b := mul_le_mul_of_nonneg_right factor
      (mul_nonneg (Nat.cast_nonneg (roundingHeight D.requestCount))
        (realTariffPayment_nonneg D g hg C zero mono))
    refine (bound g hg).trans ?_
    convert b using 1 <;> ring
  have hK : (0:ℝ) < 69*roundingHeight D.requestCount :=
    mul_pos (by norm_num) (by exact_mod_cast roundingHeight_pos D.requestCount hh)
  refine ⟨menu,fun a => (Classical.choose_spec (choices a)).1,route,?_,wide⟩
  exact tariff_inf_bound D seed hseed C route hK wide

theorem subadditive_oracle_optimum_rounding (D : GraphData) (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)
    (C : Fin D.resourceCount → ℝ → ℝ) (zero : ∀ a, C a 0 = 0)
    (mono : ∀ a, MonotoneOn (C a) (Set.Icc 0 (∑ i, demand D i)))
    (subadditive : ∀ a, SubadditiveOn (∑ i, demand D i) (C a))
    (oracle : ∀ a, RationalValueOracle (∑ i, demand D i) (C a)) :
    ∃ menu : Fin D.resourceCount → RationalIndexedMenu,
      (∀ a, (menu a).count ≤ D.requestCount*1025) ∧
      ∃ route : D.toInstance.IntegralRouting,
        integralTariffCost D C route ≤ 138*roundingHeight D.requestCount*realTariffValue D C ∧
        ∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
          integralTariffCost D C route ≤ 138*roundingHeight D.requestCount*realTariffPayment D g hg C := by
  have choices := fun a => rational_subadditive_menu_for_demands hh (by norm_num : 0 < (1024:ℕ))
    D.demand D.demand_pos (zero a) (mono a) (subadditive a) (oracle a)
  let menu : Fin D.resourceCount → RationalIndexedMenu := fun a => Classical.choose (choices a)
  have sandwich := fun a => (Classical.choose_spec (choices a)).2
  obtain ⟨route,bound⟩ := optimized_menu_sandwich_rounding D seed hseed hh C (2+1/(1024:ℝ)) menu sandwich
  have wide : ∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
      integralTariffCost D C route ≤ 138*roundingHeight D.requestCount*realTariffPayment D g hg C := by
    intro g hg
    have factor : (342/5:ℝ)*(2+1/1024) ≤ 138 := by norm_num
    have b := mul_le_mul_of_nonneg_right factor
      (mul_nonneg (Nat.cast_nonneg (roundingHeight D.requestCount))
        (realTariffPayment_nonneg D g hg C zero mono))
    refine (bound g hg).trans ?_
    convert b using 1 <;> ring
  have hK : (0:ℝ) < 138*roundingHeight D.requestCount :=
    mul_pos (by norm_num) (by exact_mod_cast roundingHeight_pos D.requestCount hh)
  refine ⟨menu,fun a => (Classical.choose_spec (choices a)).1,route,?_,wide⟩
  exact tariff_inf_bound D seed hseed C route hK wide

#print axioms concave_oracle_optimum_rounding
#print axioms subadditive_oracle_optimum_rounding
end BuyAtBulkTight.Tariff.GraphLayers
