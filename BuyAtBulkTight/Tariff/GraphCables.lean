import BuyAtBulkTight.Tariff.RationalCables
import BuyAtBulkTight.Tariff.GlobalMenuOptimum
import BuyAtBulkTight.Tariff.GraphIntegral

/-! Actual integer cable installations on an optimized original-graph routing. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal.GraphResources
open scoped BigOperators

variable (D : GraphData) {A : Fin D.resourceCount → Type} [∀ a, Fintype (A a)]
  [∀ a, Nonempty (A a)] (C : ∀ a, RationalCableMenu (A a))

def cableCost (count : ∀ a, A a → ℕ) : ℝ := ∑ a, (C a).toReal.installationCost (count a)

def cableFeasible (route : D.toInstance.IntegralRouting) (count : ∀ a, A a → ℕ) : Prop :=
  ∀ a, (C a).toReal.Feasible (routedLoad D route a) (count a)

theorem cableCost_nonneg (count : ∀ a, A a → ℕ) : 0 ≤ cableCost D C count :=
  Finset.sum_nonneg (fun a _ => (C a).toReal.installationCost_nonneg (count a))

theorem integral_menu_le_cable (route : D.toInstance.IntegralRouting) (count : ∀ a, A a → ℕ)
    (feasible : cableFeasible D C route count) :
    integralTariffCost D (fun a => (C a).affine.toReal.value) route ≤ 2*cableCost D C count := by
  unfold integralTariffCost cableCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simp only [(C a).affine_toReal]
  exact (C a).toReal.value_le_twice_installation (count a) (routedLoad D route a)
    (routedLoad_nonneg D route a) (feasible a)

/-- A single optimized routing with actual integer installations is
within `138 H` of every feasible routed installation. -/
theorem cable_graph_approximation (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount) :
    ∃ (route : D.toInstance.IntegralRouting) (count : ∀ a, A a → ℕ),
      cableFeasible D C route count ∧
      ∀ (baseline : D.toInstance.IntegralRouting) (other : ∀ a, A a → ℕ),
        cableFeasible D C baseline other → cableCost D C count ≤
          138*roundingHeight D.requestCount*cableCost D C other := by
  obtain ⟨f,hf,hmin,_⟩ := finite_menu_benchmark_attained D (fun a => (C a).affine) seed hseed
  obtain ⟨route,routing_cost⟩ := rational_finite_menu_graph_routing D f hf hh (fun a => (C a).affine)
  have choices := fun a => (C a).toReal.exists_installation_le_value (routedLoad D route a) (routedLoad_nonneg D route a)
  let count : ∀ a, A a → ℕ := fun a => Classical.choose (choices a)
  have paid : cableCost D C count ≤ integralTariffCost D (fun a => (C a).affine.toReal.value) route := by
    apply Finset.sum_le_sum
    intro a _
    simp only [(C a).affine_toReal]
    exact (Classical.choose_spec (choices a)).2
  refine ⟨route,count,fun a => (Classical.choose_spec (choices a)).1,?_⟩
  intro baseline other feasible
  have minimum := hmin (D.toInstance.toFractional baseline) (D.toInstance.toFractional_feasible baseline)
  rw [integral_fractionalTariffPayment D baseline _ (fun a => (C a).affine.toReal.value_zero)] at minimum
  have factor_nonneg : (0:ℝ) ≤ (342/5:ℝ)*roundingHeight D.requestCount := by positivity
  have menu_bound := integral_menu_le_cable D C baseline other feasible
  have result := paid.trans (routing_cost.trans
    (mul_le_mul_of_nonneg_left (minimum.trans menu_bound) factor_nonneg))
  have factor : (342/5:ℝ)*2 ≤ 138 := by norm_num
  have final := mul_le_mul_of_nonneg_right factor
    (mul_nonneg (Nat.cast_nonneg (roundingHeight D.requestCount)) (cableCost_nonneg D C other))
  refine result.trans ?_
  convert final using 1 <;> ring

#print axioms cable_graph_approximation
end BuyAtBulkTight.Tariff.GraphLayers
