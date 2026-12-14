import BuyAtBulkTight.Tariff.AttainableLoads

/-! Applying the actual query menus and the `68.4 H` rounder. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal.GraphResources
open scoped BigOperators

def integralTariffCost (D : GraphData) (C : Fin D.resourceCount → ℝ → ℝ)
    (route : D.toInstance.IntegralRouting) : ℝ := ∑ a, C a (routedLoad D route a)

def fractionalTariffPayment (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (C : Fin D.resourceCount → ℝ → ℝ) : ℝ :=
  ∑ a, (resourceLayers D f hf a).payment (C a)

theorem fractionalTariffPayment_nonneg (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (C : Fin D.resourceCount → ℝ → ℝ)
    (zero : ∀ a, C a 0 = 0) (mono : ∀ a, MonotoneOn (C a) (Set.Icc 0 (∑ i, demand D i))) :
    0 ≤ fractionalTariffPayment D f hf C := by
  apply Finset.sum_nonneg
  intro a _
  apply (resourceLayers D f hf a).payment_nonneg
  intro u hu huD
  have total : demandPrefix (resourceLayers D f hf a).demand D.requestCount = ∑ i, demand D i :=
    sortedLayers.total_demand _ _ _ _ _
  rw [total] at huD
  have b := mono a ⟨le_rfl,hu.trans huD⟩ ⟨hu,huD⟩ hu
  simpa only [zero a] using b

/-- A finite-menu sandwich on attainable loads transfers to the graph. -/
theorem menu_comparison_rounding (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount)
    (C : Fin D.resourceCount → ℝ → ℝ) (alpha : ℝ) (menu : Fin D.resourceCount → IndexedMenu)
    (sandwich : ∀ a (S : Finset (Fin D.requestCount)),
      C a (∑ i ∈ S, demand D i) ≤ (menu a).value (∑ i ∈ S, demand D i) ∧
      (menu a).value (∑ i ∈ S, demand D i) ≤ alpha * C a (∑ i ∈ S, demand D i)) :
    ∃ route : D.toInstance.IntegralRouting,
      integralTariffCost D C route ≤ (342/5 : ℝ) * roundingHeight D.requestCount * alpha *
        fractionalTariffPayment D f hf C := by
  obtain ⟨route,menu_cost⟩ := finite_menu_graph_routing D f hf hh menu
  have original_cost : integralTariffCost D C route ≤ ∑ a, (menu a).value (routedLoad D route a) := by
    apply Finset.sum_le_sum
    intro a _
    obtain ⟨S,hS⟩ := routed_load_subset D route a
    rw [hS]
    exact (sandwich a S).1
  have payment : (∑ a, (resourceLayers D f hf a).payment (menu a).value) ≤
      alpha * fractionalTariffPayment D f hf C := by
    unfold fractionalTariffPayment
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => payment_menu_le D f hf a (menu a) (C a) alpha
      (fun S => (sandwich a S).2))
  refine ⟨route,original_cost.trans (menu_cost.trans ?_)⟩
  have b := mul_le_mul_of_nonneg_left payment
    (show (0:ℝ) ≤ (342/5:ℝ) * roundingHeight D.requestCount by positivity)
  convert b using 1 <;> ring

theorem concave_query_graph_routing (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount)
    (C : Fin D.resourceCount → ℝ → ℝ) (zero : ∀ a, C a 0 = 0)
    (mono : ∀ a, MonotoneOn (C a) (Set.Icc 0 (∑ i, demand D i)))
    (concave : ∀ a, ConcaveOn ℝ (Set.Icc 0 (∑ i, demand D i)) (C a)) :
    ∃ route : D.toInstance.IntegralRouting,
      integralTariffCost D C route ≤ 69 * roundingHeight D.requestCount * fractionalTariffPayment D f hf C := by
  have choices := fun a => concave_menu_for_demands hh (by norm_num : 0 < (1024:ℕ))
    (demand D) (demand_pos D) (zero a) (mono a) (concave a)
  let menu : Fin D.resourceCount → IndexedMenu := fun a => Classical.choose (choices a)
  have sandwich := fun a => (Classical.choose_spec (choices a)).2
  obtain ⟨route,bound⟩ := menu_comparison_rounding D f hf hh C (1+1/(1024:ℝ)) menu sandwich
  have nonnegative := fractionalTariffPayment_nonneg D f hf C zero mono
  refine ⟨route,bound.trans ?_⟩
  have factor : (342/5:ℝ)*(1+1/1024) ≤ 69 := by norm_num
  have b := mul_le_mul_of_nonneg_right factor
    (mul_nonneg (Nat.cast_nonneg (roundingHeight D.requestCount)) nonnegative)
  convert b using 1 <;> ring

theorem subadditive_query_graph_routing (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount)
    (C : Fin D.resourceCount → ℝ → ℝ) (zero : ∀ a, C a 0 = 0)
    (mono : ∀ a, MonotoneOn (C a) (Set.Icc 0 (∑ i, demand D i)))
    (subadditive : ∀ a, SubadditiveOn (∑ i, demand D i) (C a)) :
    ∃ route : D.toInstance.IntegralRouting,
      integralTariffCost D C route ≤ 138 * roundingHeight D.requestCount * fractionalTariffPayment D f hf C := by
  have choices := fun a => subadditive_menu_for_demands hh (by norm_num : 0 < (1024:ℕ))
    (demand D) (demand_pos D) (zero a) (mono a) (subadditive a)
  let menu : Fin D.resourceCount → IndexedMenu := fun a => Classical.choose (choices a)
  have sandwich := fun a => (Classical.choose_spec (choices a)).2
  obtain ⟨route,bound⟩ := menu_comparison_rounding D f hf hh C (2+1/(1024:ℝ)) menu sandwich
  have nonnegative := fractionalTariffPayment_nonneg D f hf C zero mono
  refine ⟨route,bound.trans ?_⟩
  have factor : (342/5:ℝ)*(2+1/1024) ≤ 138 := by norm_num
  have b := mul_le_mul_of_nonneg_right factor
    (mul_nonneg (Nat.cast_nonneg (roundingHeight D.requestCount)) nonnegative)
  convert b using 1 <;> ring

#print axioms concave_query_graph_routing
#print axioms subadditive_query_graph_routing
end BuyAtBulkTight.Tariff.GraphLayers
