import BuyAtBulkTight.Tariff.RealMenuIdentity

/-! Exact optimization and rounding against the full real tariff benchmark. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding

variable (D : GraphData) {A : Fin D.resourceCount → Type}
  [∀ a, Fintype (A a)] [∀ a, Nonempty (A a)] (M : ∀ a, RationalMenu (A a))

theorem finite_menu_real_benchmark_attained (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) :
    ∃ (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f),
      (∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
        fractionalTariffPayment D f hf (fun a => (M a).toReal.value) ≤
          realTariffPayment D g hg (fun a => (M a).toReal.value)) ∧
      realTariffValue D (fun a => (M a).toReal.value) =
        fractionalTariffPayment D f hf (fun a => (M a).toReal.value) := by
  obtain ⟨s,hmin⟩ := GlobalMenuLP.minimum_from_fractional D.toInstance A
    (fun a => (M a).buying) (fun a => (M a).rental) seed hseed (fun a => Classical.choice inferInstance)
  have eqcost := (menu_minimum_bridge D M s hmin).1
  have lower : ∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
      fractionalTariffPayment D s.toFractional s.toFractional_feasible (fun a => (M a).toReal.value) ≤
        realTariffPayment D g hg (fun a => (M a).toReal.value) := by
    intro g hg
    rw [eqcost]
    have b := GlobalMenuLP.minimum_le_real D.toInstance A (fun a => (M a).buying)
      (fun a => (M a).rental) s hmin (realExactGlobalMenu D g hg M)
    rwa [realExactGlobalMenu_cost] at b
  refine ⟨s.toFractional,s.toFractional_feasible,lower,?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨castFractional D.toInstance s.toFractional,
    (realLPCast D.toInstance s.toFractional).1.mpr s.toFractional_feasible,
    realTariffPayment_cast D s.toFractional s.toFractional_feasible _⟩,?_⟩
  rintro c ⟨g,hg,rfl⟩
  exact lower g hg

theorem finite_menu_real_optimum_rounding (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount) :
    ∃ (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f),
      (∀ (g : RealFractionalSolution D.toInstance) (hg : RealFeasible D.toInstance g),
        fractionalTariffPayment D f hf (fun a => (M a).toReal.value) ≤
          realTariffPayment D g hg (fun a => (M a).toReal.value)) ∧
      realTariffValue D (fun a => (M a).toReal.value) =
        fractionalTariffPayment D f hf (fun a => (M a).toReal.value) ∧
      ∃ route : D.toInstance.IntegralRouting,
        integralTariffCost D (fun a => (M a).toReal.value) route ≤
          (342/5 : ℝ) * roundingHeight D.requestCount * realTariffValue D (fun a => (M a).toReal.value) := by
  obtain ⟨f,hf,hmin,hvalue⟩ := finite_menu_real_benchmark_attained D M seed hseed
  obtain ⟨route,bound⟩ := rational_finite_menu_graph_routing D f hf hh M
  rw [← hvalue] at bound
  exact ⟨f,hf,hmin,hvalue,route,bound⟩

#print axioms finite_menu_real_benchmark_attained
#print axioms finite_menu_real_optimum_rounding
end BuyAtBulkTight.Tariff.GraphLayers
