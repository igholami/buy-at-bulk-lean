import BuyAtBulkTight.Tariff.IntegralLayers
import BuyAtBulkTight.Tariff.GraphQuery
import BuyAtBulk.Model.IntegralEmbedding

/-! The graph layer benchmark extends integral tariff cost exactly. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

theorem sorted_integral_payment {h : ℕ} (z demand : Fin h → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i)
    (integral : ∀ i, z i = 0 ∨ z i = 1) {C : ℝ → ℝ} (zero : C 0 = 0) :
    (sortedLayers z demand hz0 hz1 hd).payment C = C (∑ i, if z i = 1 then demand i else 0) := by
  have hi : ∀ j < h, (sortedLayers z demand hz0 hz1 hd).throughput j = 0 ∨
      (sortedLayers z demand hz0 hz1 hd).throughput j = 1 := by
    intro j hj
    have he := sortedLayers.throughput_at z demand hz0 hz1 hd ⟨j,hj⟩
    change (sortedLayers z demand hz0 hz1 hd).throughput j = _ at he
    rw [he]
    exact integral _
  rw [ThroughputLayers.integral_payment _ hi zero,Finset.sum_range]
  congr 1
  simp only [sortedLayers.throughput_at,sortedLayers.demand_at]
  exact Equiv.sum_comp (descendingOrder z) (fun i => if z i = 1 then demand i else 0)

namespace GraphLayers
open BuyAtBulk BuyAtBulkTight.Marginal.GraphResources

theorem integral_resource_payment (D : GraphData) (route : D.toInstance.IntegralRouting)
    (a : Fin D.resourceCount) {C : ℝ → ℝ} (zero : C 0 = 0) :
    (resourceLayers D (D.toInstance.toFractional route) (D.toInstance.toFractional_feasible route) a).payment C =
      C (routedLoad D route a) := by
  have hi : ∀ i, (D.toInstance.resourceFlow (D.toInstance.toFractional route) i a : ℝ) = 0 ∨
      (D.toInstance.resourceFlow (D.toInstance.toFractional route) i a : ℝ) = 1 := by
    intro i
    rw [Instance.toFractional_resourceFlow]
    split_ifs <;> simp
  rw [resourceLayers,sorted_integral_payment _ _ _ _ _ hi zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Instance.toFractional_resourceFlow]
  by_cases hm : a ∈ D.toInstance.uses (route.path i) <;> simp [hm,demand]

theorem integral_fractionalTariffPayment (D : GraphData) (route : D.toInstance.IntegralRouting)
    (C : Fin D.resourceCount → ℝ → ℝ) (zero : ∀ a, C a 0 = 0) :
    fractionalTariffPayment D (D.toInstance.toFractional route) (D.toInstance.toFractional_feasible route) C =
      integralTariffCost D C route := by
  exact Finset.sum_congr rfl (fun a _ => integral_resource_payment D route a (zero a))

end GraphLayers
end BuyAtBulkTight.Tariff
