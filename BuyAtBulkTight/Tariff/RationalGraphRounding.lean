import BuyAtBulkTight.Tariff.RationalLocalExact
import BuyAtBulkTight.Tariff.GraphQuery

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal.GraphResources
open scoped BigOperators

theorem routedLoad_nonneg (D : GraphData) (route : D.toInstance.IntegralRouting) (a : Fin D.resourceCount) :
    0 ≤ routedLoad D route a := by
  obtain ⟨S,hS⟩ := routed_load_subset D route a
  rw [hS]
  exact Finset.sum_nonneg (fun i _ => (demand_pos D i).le)

theorem rational_finite_menu_graph_routing (D : GraphData) {A : Fin D.resourceCount → Type}
    [∀ a, Fintype (A a)] [∀ a, Nonempty (A a)]
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount)
    (M : ∀ a, RationalMenu (A a)) :
    ∃ routing : D.toInstance.IntegralRouting,
      integralTariffCost D (fun a => (M a).toReal.value) routing ≤
        (342/5 : ℝ) * roundingHeight D.requestCount *
          fractionalTariffPayment D f hf (fun a => (M a).toReal.value) := by
  obtain ⟨route,bound⟩ := finite_menu_graph_routing D f hf hh (fun a => (M a).toIndexed)
  have left : (∑ a, (M a).toIndexed.value (routedLoad D route a)) =
      integralTariffCost D (fun a => (M a).toReal.value) route := by
    apply Finset.sum_congr rfl
    intro a _
    exact (M a).toIndexed_value (routedLoad_nonneg D route a)
  have right : (∑ a, (resourceLayers D f hf a).payment (M a).toIndexed.value) =
      fractionalTariffPayment D f hf (fun a => (M a).toReal.value) := by
    apply Finset.sum_congr rfl
    intro a _
    exact (M a).toIndexed_payment (resourceLayers D f hf a)
  rw [left,right] at bound
  exact ⟨route,bound⟩

end BuyAtBulkTight.Tariff.GraphLayers
