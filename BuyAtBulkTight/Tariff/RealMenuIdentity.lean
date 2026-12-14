import BuyAtBulkTight.Tariff.RealMenuAllocation
import BuyAtBulkTight.Tariff.GlobalMenuReal

/-! Every real path distribution has an exact feasible global menu allocation. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

variable (D : GraphData) {A : Fin D.resourceCount → Type}
  [∀ a, Fintype (A a)] [∀ a, Nonempty (A a)]
  (f : RealFractionalSolution D.toInstance) (hf : RealFeasible D.toInstance f)
  (M : ∀ a, RationalMenu (A a))

def realExactGlobalMenu : RealGlobalMenuSolution D.toInstance A where
  flow := f.2
  opening a := (realLocalAllocation D f hf M a).opening
  usage i a := (realLocalAllocation D f hf M a).usage (realRank D f a i)
  flow_nonneg := hf.2.1
  flow_unit := hf.2.2.2.1
  flow_forbidden := hf.2.2.1
  opening_nonneg a := (realLocalAllocation D f hf M a).opening_nonneg
  usage_nonneg i a := (realLocalAllocation D f hf M a).usage_nonneg (realRank D f a i)
  capacity i a := (realLocalAllocation D f hf M a).capacity (realRank D f a i)
  throughput i a := realLocal_throughput D f hf M a i
  opening_total a := (realLocalAllocation D f hf M a).opening_total

theorem realExactGlobalMenu_cost :
    (realExactGlobalMenu D f hf M).cost (fun a => (M a).buying) (fun a => (M a).rental) =
      realTariffPayment D f hf (fun a => (M a).toReal.value) := by
  unfold RealGlobalMenuSolution.cost realTariffPayment
  apply Finset.sum_congr rfl
  intro a _
  change (∑ option, ((M a).toReal.buying option * (realLocalAllocation D f hf M a).opening option +
    (M a).toReal.rental option * ∑ i, demand D i * (realLocalAllocation D f hf M a).usage
      (realRank D f a i) option)) = _
  simp_rw [realLocal_rental D f hf M a]
  exact realLocal_cost D f hf M a

end BuyAtBulkTight.Tariff.GraphLayers
