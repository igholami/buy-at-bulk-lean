import BuyAtBulkTight.Tariff.GraphMenus
import BuyAtBulkTight.Tariff.SortedDemands

/-! Only subset sums of the original demands enter payments or outputs. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

theorem sorted_layer_load_subset {h : ℕ} (z demand : Fin h → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i) (j : Fin h) :
    ∃ S : Finset (Fin h), (sortedLayers z demand hz0 hz1 hd).load j.val = ∑ i ∈ S, demand i := by
  classical
  let e : Fin (j.val+1) → Fin h := fun k => descendingOrder z ⟨k.val,by omega⟩
  have ei : Function.Injective e := by
    intro a b hab
    apply Fin.ext
    have hv := (descendingOrder z).injective hab
    exact congrArg (fun x : Fin h => x.val) hv
  refine ⟨Finset.univ.image e,?_⟩
  rw [Finset.sum_image (fun a _ b _ he => ei he)]
  unfold ThroughputLayers.load demandPrefix
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro k _
  exact sortedLayers.demand_at z demand hz0 hz1 hd ⟨k.val,by omega⟩

namespace GraphLayers
open BuyAtBulk BuyAtBulkTight.Marginal.GraphResources

theorem resource_load_subset (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (a : Fin D.resourceCount) (j : Fin D.requestCount) :
    ∃ S : Finset (Fin D.requestCount), (resourceLayers D f hf a).load j.val = ∑ i ∈ S, demand D i :=
  sorted_layer_load_subset _ _ _ _ _ j

theorem routed_load_subset (D : GraphData) (route : D.toInstance.IntegralRouting) (a : Fin D.resourceCount) :
    ∃ S : Finset (Fin D.requestCount), routedLoad D route a = ∑ i ∈ S, demand D i := by
  classical
  refine ⟨Finset.univ.filter (fun i => a ∈ D.toInstance.uses (route.path i)),?_⟩
  simp only [routedLoad,Finset.sum_filter,demand,mul_ite,mul_one,mul_zero]

theorem payment_menu_le (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (a : Fin D.resourceCount) (menu : IndexedMenu)
    (C : ℝ → ℝ) (alpha : ℝ)
    (bound : ∀ S : Finset (Fin D.requestCount),
      menu.value (∑ i ∈ S, demand D i) ≤ alpha * C (∑ i ∈ S, demand D i)) :
    (resourceLayers D f hf a).payment menu.value ≤ alpha * (resourceLayers D f hf a).payment C := by
  unfold ThroughputLayers.payment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨S,hS⟩ := resource_load_subset D f hf a ⟨j,Finset.mem_range.mp hj⟩
  have b := bound S
  change _ = _ at hS
  rw [← hS] at b
  have weighted := mul_le_mul_of_nonneg_left b ((resourceLayers D f hf a).width_nonneg (Finset.mem_range.mp hj))
  convert weighted using 1 <;> ring

end GraphLayers
end BuyAtBulkTight.Tariff
