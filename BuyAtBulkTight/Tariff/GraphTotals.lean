import BuyAtBulkTight.Tariff.GraphQuery
import BuyAtBulkTight.Tariff.FiniteAggregation

/-! The universal list also controls total cost for each collection of tariffs. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal.GraphResources
open scoped BigOperators

theorem total_expectation_le {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω)
    (D : GraphData) (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (routes : Ω → D.toInstance.IntegralRouting) (C : Fin D.resourceCount → ℝ → ℝ) (K : ℝ)
    (bound : ∀ a, law.expect (fun ω => C a (routedLoad D (routes ω) a)) ≤
      K * (resourceLayers D f hf a).payment (C a)) :
    law.expect (fun ω => integralTariffCost D C (routes ω)) ≤ K * fractionalTariffPayment D f hf C := by
  unfold integralTariffCost fractionalTariffPayment
  rw [law.expect_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun a _ => bound a)

theorem universal_graph_total_family (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    ∃ (n : ℕ) (hn : 0 < n) (routes : Fin n → D.toInstance.IntegralRouting),
      n ≤ 4*1024^2*(1024+1)*
        (2*(Fintype.card (Ordinary D)*(D.requestCount+1)+2*D.requestCount))^2 ∧
      (∀ (C : Fin D.resourceCount → ℝ → ℝ), (∀ a, C a 0 = 0) →
        (∀ a, MonotoneOn (C a) (Set.Icc 0 (∑ i, demand D i))) →
        (∀ a, ConcaveOn ℝ (Set.Icc 0 (∑ i, demand D i)) (C a)) →
        (uniformLaw n hn).expect (fun ω => integralTariffCost D C (routes ω)) ≤
          69 * roundingHeight D.requestCount * fractionalTariffPayment D f hf C ∧
        ∃ ω, integralTariffCost D C (routes ω) ≤
          69 * roundingHeight D.requestCount * fractionalTariffPayment D f hf C) ∧
      (∀ (C : Fin D.resourceCount → ℝ → ℝ), (∀ a, C a 0 = 0) →
        (∀ a, MonotoneOn (C a) (Set.Icc 0 (∑ i, demand D i))) →
        (∀ a, SubadditiveOn (∑ i, demand D i) (C a)) →
        (uniformLaw n hn).expect (fun ω => integralTariffCost D C (routes ω)) ≤
          138 * roundingHeight D.requestCount * fractionalTariffPayment D f hf C ∧
        ∃ ω, integralTariffCost D C (routes ω) ≤
          138 * roundingHeight D.requestCount * fractionalTariffPayment D f hf C) := by
  obtain ⟨n,hn,routes,size,hc,hs⟩ := universal_graph_routing_family D f hf hh
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨n,hn,routes,size,?_,?_⟩
  · intro C zero mono concave
    have b := total_expectation_le (uniformLaw n hn) D f hf routes C
      (69 * roundingHeight D.requestCount) (fun a => hc a (C a) (zero a) (mono a) (concave a))
    obtain ⟨ω,hω⟩ := (uniformLaw n hn).exists_le_expect (fun ω => integralTariffCost D C (routes ω))
    exact ⟨b,ω,hω.trans b⟩
  · intro C zero mono subadditive
    have b := total_expectation_le (uniformLaw n hn) D f hf routes C
      (138 * roundingHeight D.requestCount) (fun a => hs a (C a) (zero a) (mono a) (subadditive a))
    obtain ⟨ω,hω⟩ := (uniformLaw n hn).exists_le_expect (fun ω => integralTariffCost D C (routes ω))
    exact ⟨b,ω,hω.trans b⟩

#print axioms universal_graph_total_family
end BuyAtBulkTight.Tariff.GraphLayers
