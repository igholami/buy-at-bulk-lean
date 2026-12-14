import BuyAtBulkTight.Tariff.RealMenuOptimum
import BuyAtBulkTight.Tariff.RationalDemandMenus

/-! The optimized query menu is compared with every real fractional routing. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal.GraphResources
open scoped BigOperators

theorem real_resource_load_subset (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (a : Fin D.resourceCount) (j : Fin D.requestCount) :
    ∃ S : Finset (Fin D.requestCount), (realResourceLayers D f hf a).load j.val = ∑ i ∈ S, demand D i :=
  sorted_layer_load_subset _ _ _ _ _ j

theorem realTariffPayment_nonneg (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (C : Fin D.resourceCount → ℝ → ℝ)
    (zero : ∀ a, C a 0 = 0) (mono : ∀ a, MonotoneOn (C a) (Set.Icc 0 (∑ i, demand D i))) :
    0 ≤ realTariffPayment D f hf C := by
  apply Finset.sum_nonneg
  intro a _
  apply (realResourceLayers D f hf a).payment_nonneg
  intro u hu huD
  have total : demandPrefix (realResourceLayers D f hf a).demand D.requestCount = ∑ i, demand D i :=
    sortedLayers.total_demand _ _ _ _ _
  rw [total] at huD
  have b := mono a ⟨le_rfl,hu.trans huD⟩ ⟨hu,huD⟩ hu
  simpa only [zero a] using b

theorem real_payment_menu_le (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (a : Fin D.resourceCount) (menu : RationalIndexedMenu)
    (C : ℝ → ℝ) (alpha : ℝ)
    (bound : ∀ S : Finset (Fin D.requestCount), menu.value (∑ i ∈ S, demand D i) ≤ alpha*C (∑ i ∈ S, demand D i)) :
    (realResourceLayers D f hf a).payment menu.value ≤ alpha*(realResourceLayers D f hf a).payment C := by
  unfold ThroughputLayers.payment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨S,hS⟩ := real_resource_load_subset D f hf a ⟨j,Finset.mem_range.mp hj⟩
  have b := bound S
  rw [← hS] at b
  have weighted := mul_le_mul_of_nonneg_left b ((realResourceLayers D f hf a).width_nonneg (Finset.mem_range.mp hj))
  convert weighted using 1 <;> ring

theorem optimized_menu_sandwich_rounding (D : GraphData) (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)
    (C : Fin D.resourceCount → ℝ → ℝ) (alpha : ℝ) (menu : Fin D.resourceCount → RationalIndexedMenu)
    (sandwich : ∀ a (S : Finset (Fin D.requestCount)),
      C a (∑ i ∈ S, demand D i) ≤ (menu a).value (∑ i ∈ S, demand D i) ∧
      (menu a).value (∑ i ∈ S, demand D i) ≤ alpha*C a (∑ i ∈ S, demand D i)) :
    ∃ route : D.toInstance.IntegralRouting,
      ∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
        integralTariffCost D C route ≤ (342/5:ℝ)*roundingHeight D.requestCount*alpha*realTariffPayment D g hg C := by
  obtain ⟨f,hf,hmin,_⟩ := finite_menu_real_benchmark_attained D (fun a => (menu a).menu) seed hseed
  obtain ⟨route,menu_cost⟩ := rational_finite_menu_graph_routing D f hf hh (fun a => (menu a).menu)
  have original_cost : integralTariffCost D C route ≤ integralTariffCost D (fun a => (menu a).value) route := by
    apply Finset.sum_le_sum
    intro a _
    obtain ⟨S,hS⟩ := routed_load_subset D route a
    rw [hS]
    exact (sandwich a S).1
  refine ⟨route,?_⟩
  intro g hg
  have payment : realTariffPayment D g hg (fun a => (menu a).value) ≤ alpha*realTariffPayment D g hg C := by
    unfold realTariffPayment
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => real_payment_menu_le D g hg a (menu a) (C a) alpha
      (fun S => (sandwich a S).2))
  have constant : (0:ℝ) ≤ (342/5:ℝ)*roundingHeight D.requestCount := by positivity
  have first := original_cost.trans (menu_cost.trans (mul_le_mul_of_nonneg_left (hmin g hg) constant))
  have second := mul_le_mul_of_nonneg_left payment constant
  exact (first.trans second).trans_eq (by ring)

theorem tariff_inf_bound (D : GraphData) (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) (C : Fin D.resourceCount → ℝ → ℝ)
    (route : D.toInstance.IntegralRouting) {K : ℝ} (hK : 0 < K)
    (bound : ∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
      integralTariffCost D C route ≤ K*realTariffPayment D g hg C) :
    integralTariffCost D C route ≤ K*realTariffValue D C := by
  have lower : integralTariffCost D C route / K ≤ realTariffValue D C := by
    apply le_csInf
    · exact ⟨_,castFractional D.toInstance seed,(realLPCast D.toInstance seed).1.mpr hseed,rfl⟩
    · rintro c ⟨g,hg,rfl⟩
      apply (div_le_iff₀ hK).mpr
      simpa only [mul_comm] using bound g hg
  have b := (div_le_iff₀ hK).mp lower
  simpa only [mul_comm] using b

end BuyAtBulkTight.Tariff.GraphLayers
