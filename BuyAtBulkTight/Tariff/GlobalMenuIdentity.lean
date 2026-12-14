import BuyAtBulkTight.Tariff.GlobalMenuLP
import BuyAtBulkTight.Tariff.RationalLocalExact
import BuyAtBulkTight.Tariff.GraphQuery

/-! The actual global rational menu LP has exactly the layer benchmark. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk
open scoped BigOperators

variable (D : GraphData) {A : Fin D.resourceCount → Type} [∀ a, Fintype (A a)]

theorem rational_throughput_nonneg (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    0 ≤ D.toInstance.resourceFlow f i a := by
  exact_mod_cast throughput_nonneg D f hf i a

theorem rational_throughput_le_one (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    D.toInstance.resourceFlow f i a ≤ 1 := by
  exact_mod_cast throughput_le_one D f hf i a

def localRationalChoice [∀ a, Nonempty (A a)] (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (M : ∀ a, RationalMenu (A a)) (a : Fin D.resourceCount) :
    RationalMenuSolution (fun i => D.toInstance.resourceFlow f i a) (A a) :=
  Classical.choose (rational_local_exact (fun i => D.toInstance.resourceFlow f i a) D.demand
    (fun i => rational_throughput_nonneg D f hf i a)
    (fun i => rational_throughput_le_one D f hf i a) D.demand_pos (M a))

theorem localRationalChoice_cost [∀ a, Nonempty (A a)] (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (M : ∀ a, RationalMenu (A a)) (a : Fin D.resourceCount) :
    ((localRationalChoice D f hf M a).cost D.demand (M a) : ℝ) =
      (resourceLayers D f hf a).payment (M a).toReal.value :=
  (Classical.choose_spec (rational_local_exact (fun i => D.toInstance.resourceFlow f i a) D.demand
    (fun i => rational_throughput_nonneg D f hf i a)
    (fun i => rational_throughput_le_one D f hf i a) D.demand_pos (M a))).1

def exactGlobalMenu [∀ a, Nonempty (A a)] (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (M : ∀ a, RationalMenu (A a)) : GlobalMenuSolution D.toInstance A where
  flow := f.flow
  opening a := (localRationalChoice D f hf M a).opening
  usage i a := (localRationalChoice D f hf M a).usage i
  flow_nonneg := hf.2.1
  flow_unit := hf.2.2.2.1
  flow_forbidden := hf.2.2.1
  opening_nonneg a := (localRationalChoice D f hf M a).opening_nonneg
  usage_nonneg i a := (localRationalChoice D f hf M a).usage_nonneg i
  capacity i a := (localRationalChoice D f hf M a).capacity i
  throughput i a := (localRationalChoice D f hf M a).throughput i
  opening_total a := (localRationalChoice D f hf M a).opening_total

theorem exactGlobalMenu_cost [∀ a, Nonempty (A a)] (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (M : ∀ a, RationalMenu (A a)) :
    ((exactGlobalMenu D f hf M).cost (fun a => (M a).buying) (fun a => (M a).rental) : ℝ) =
      fractionalTariffPayment D f hf (fun a => (M a).toReal.value) := by
  unfold GlobalMenuSolution.cost fractionalTariffPayment
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact localRationalChoice_cost D f hf M a

def globalToLocal (s : GlobalMenuSolution D.toInstance A) (a : Fin D.resourceCount) :
    RationalMenuSolution (fun i => D.toInstance.resourceFlow s.toFractional i a) (A a) where
  opening := s.opening a
  usage i := s.usage i a
  opening_nonneg := s.opening_nonneg a
  usage_nonneg i := s.usage_nonneg i a
  capacity i := s.capacity i a
  throughput i := s.throughput i a
  opening_total := s.opening_total a

theorem global_payment_le_cost [∀ a, Nonempty (A a)] (s : GlobalMenuSolution D.toInstance A)
    (M : ∀ a, RationalMenu (A a)) :
    fractionalTariffPayment D s.toFractional s.toFractional_feasible (fun a => (M a).toReal.value) ≤
      (s.cost (fun a => (M a).buying) (fun a => (M a).rental) : ℝ) := by
  unfold fractionalTariffPayment GlobalMenuSolution.cost
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro a _
  exact RationalMenuSolution.payment_le_cost (fun i => D.toInstance.resourceFlow s.toFractional i a)
    D.demand (fun i => rational_throughput_nonneg D s.toFractional s.toFractional_feasible i a)
    (fun i => rational_throughput_le_one D s.toFractional s.toFractional_feasible i a)
    D.demand_pos (globalToLocal D s a) (M a)

end BuyAtBulkTight.Tariff.GraphLayers
