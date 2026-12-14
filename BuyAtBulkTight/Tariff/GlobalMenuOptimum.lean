import BuyAtBulkTight.Tariff.GlobalMenuIdentity
import BuyAtBulkTight.Tariff.CompactMenuGraphReverse
import BuyAtBulkTight.Tariff.RationalGraphRounding

/-! An attained minimum of the layer benchmark, obtained from the actual LP. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulkTight.Rounding
open scoped BigOperators

def rationalTariffValue (D : GraphData) (C : Fin D.resourceCount → ℝ → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f),
    fractionalTariffPayment D f hf C = c}

theorem tariffValue_of_minimum (D : GraphData) (C : Fin D.resourceCount → ℝ → ℝ)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (minimum : ∀ (g : D.toInstance.FractionalSolution) (hg : D.toInstance.Feasible g),
      fractionalTariffPayment D f hf C ≤ fractionalTariffPayment D g hg C) :
    rationalTariffValue D C = fractionalTariffPayment D f hf C := by
  apply IsLeast.csInf_eq
  refine ⟨⟨f,hf,rfl⟩,?_⟩
  rintro c ⟨g,hg,rfl⟩
  exact minimum g hg

variable (D : GraphData) {A : Fin D.resourceCount → Type}
  [∀ a, Fintype (A a)] [∀ a, Nonempty (A a)] (M : ∀ a, RationalMenu (A a))

theorem menu_minimum_bridge (s : GlobalMenuSolution D.toInstance A)
    (minimum : ∀ other : GlobalMenuSolution D.toInstance A,
      s.cost (fun a => (M a).buying) (fun a => (M a).rental) ≤
        other.cost (fun a => (M a).buying) (fun a => (M a).rental)) :
    fractionalTariffPayment D s.toFractional s.toFractional_feasible (fun a => (M a).toReal.value) =
      (s.cost (fun a => (M a).buying) (fun a => (M a).rental) : ℝ) ∧
    ∀ (g : D.toInstance.FractionalSolution) (hg : D.toInstance.Feasible g),
      fractionalTariffPayment D s.toFractional s.toFractional_feasible (fun a => (M a).toReal.value) ≤
        fractionalTariffPayment D g hg (fun a => (M a).toReal.value) := by
  have comparison : ∀ (g : D.toInstance.FractionalSolution) (hg : D.toInstance.Feasible g),
      (s.cost (fun a => (M a).buying) (fun a => (M a).rental) : ℝ) ≤
        fractionalTariffPayment D g hg (fun a => (M a).toReal.value) := by
    intro g hg
    have b := (Rat.cast_le (K := ℝ)).mpr (minimum (exactGlobalMenu D g hg M))
    rwa [exactGlobalMenu_cost] at b
  have lower := global_payment_le_cost D s M
  exact ⟨le_antisymm lower (comparison s.toFractional s.toFractional_feasible),
    fun g hg => lower.trans (comparison g hg)⟩

theorem finite_menu_benchmark_attained (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) :
    ∃ (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f),
      (∀ (g : D.toInstance.FractionalSolution) (hg : D.toInstance.Feasible g),
        fractionalTariffPayment D f hf (fun a => (M a).toReal.value) ≤
          fractionalTariffPayment D g hg (fun a => (M a).toReal.value)) ∧
      rationalTariffValue D (fun a => (M a).toReal.value) =
        fractionalTariffPayment D f hf (fun a => (M a).toReal.value) := by
  obtain ⟨s,hmin⟩ := GraphCompactMenu.compact_minimum_from_fractional D
    (fun a => Classical.choice inferInstance) (fun a => (M a).buying)
    (fun a => (M a).rental) (fun a => (M a).rental_nonneg) seed hseed
  have bound := (menu_minimum_bridge D M s hmin).2
  exact ⟨s.toFractional,s.toFractional_feasible,bound,
    tariffValue_of_minimum D _ s.toFractional s.toFractional_feasible bound⟩

/-- The finite-menu routing bound against the attained global benchmark.
The optimum is derived from the explicit rational LP and both exact
layer-allocation directions. -/
theorem finite_menu_optimum_rounding (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount) :
    ∃ (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f),
      (∀ (g : D.toInstance.FractionalSolution) (hg : D.toInstance.Feasible g),
        fractionalTariffPayment D f hf (fun a => (M a).toReal.value) ≤
          fractionalTariffPayment D g hg (fun a => (M a).toReal.value)) ∧
      rationalTariffValue D (fun a => (M a).toReal.value) =
        fractionalTariffPayment D f hf (fun a => (M a).toReal.value) ∧
      ∃ route : D.toInstance.IntegralRouting,
        integralTariffCost D (fun a => (M a).toReal.value) route ≤
          (342/5 : ℝ) * roundingHeight D.requestCount * rationalTariffValue D (fun a => (M a).toReal.value) := by
  obtain ⟨f,hf,hmin,hvalue⟩ := finite_menu_benchmark_attained D M seed hseed
  obtain ⟨route,bound⟩ := rational_finite_menu_graph_routing D f hf hh M
  rw [← hvalue] at bound
  exact ⟨f,hf,hmin,hvalue,route,bound⟩

#print axioms finite_menu_benchmark_attained
#print axioms finite_menu_optimum_rounding
end BuyAtBulkTight.Tariff.GraphLayers
