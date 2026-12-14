import BuyAtBulkTight.Spanner.PacketBoundary
import BuyAtBulkTight.Spanner.SweepCost

set_option autoImplicit false

/-! # Executing an ordinary layer from full inherited packet trees -/

namespace BuyAtBulkTight.Spanner.LayerSweep
open scoped BigOperators
universe u v w z
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} (plans : LayerPlans links n) {threshold : ℝ}

noncomputable def initial (seeds : Fin n → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = plans.node i) : SweepState links plans threshold Label where
  pending := fun i => [PlannedArrival.initial (seeds i) (located i)]
  finished := []
  purchases := []

noncomputable def result (seeds : Fin n → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = plans.node i) : SweepState links plans threshold Label :=
  (initial plans seeds located).run n

theorem initial_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (seeds : Fin n → RoutedPacket links threshold Label) (located : ∀ i, (seeds i).origin = plans.node i) :
    (initial plans seeds located).measure value = ∑ i, value (seeds i) := by
  simp [initial, SweepState.measure, PlannedArrival.initial]

theorem result_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (merge_value : ∀ {cluster : Fin n} {m : ℕ}
      (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster),
      value (PlannedArrival.merge incoming).packet = ∑ i, value (incoming i).packet)
    (seeds : Fin n → RoutedPacket links threshold Label) (located : ∀ i, (seeds i).origin = plans.node i) :
    ((result plans seeds located).finished.map (fun incoming => value incoming.2.packet)).sum =
      ∑ i, value (seeds i) :=
  (SweepState.finished_measure value @merge_value _).trans (initial_measure plans value seeds located)

theorem result_budget (seeds : Fin n → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = plans.node i) :
    (result plans seeds located).spent ≤ ∑ i, plans.activity i := by
  simpa [result, initial, SweepState.spent] using SweepState.run_budget (initial plans seeds located)

theorem result_payers_nodup (seeds : Fin n → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = plans.node i) :
    (result plans seeds located).payers.Nodup := SweepState.run_payers_nodup _ rfl n

theorem base_subset_selected (seeds : Fin n → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = plans.node i) (base : Finset Link) :
    base ⊆ (result plans seeds located).selected base := by
  classical
  exact Finset.subset_union_left

theorem result_usesOnly (seeds : Fin n → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = plans.node i) (base : Finset Link)
    (exits : plans.preselected ⊆ base) (supported : ∀ i, (seeds i).UsesOnly base) :
    (result plans seeds located).UsesOnly base := by
  apply SweepState.run_usesOnly _ base exits
  refine ⟨?_, by simp [initial]⟩
  intro i incoming member
  have equal : incoming = PlannedArrival.initial (seeds i) (located i) := by
    simpa [initial] using member
  subst incoming
  simpa [initial, SweepState.selected] using
    PlannedArrival.initial_usesOnly (seeds i) (located i) base (supported i)

theorem result_freeBound (seeds : Fin n → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = plans.node i) (depth : ℕ)
    (bounded : ∀ i, (seeds i).FreeBound depth) : (result plans seeds located).FreeBound depth := by
  apply SweepState.run_freeBound depth
  refine ⟨?_, by simp [initial]⟩
  intro i incoming member
  have equal : incoming = PlannedArrival.initial (seeds i) (located i) := by simpa [initial] using member
  subst incoming
  exact bounded i

theorem result_routeBounds (seeds : Fin n → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = plans.node i)
    (price : Link → ℝ) (originCost boundaryCost : ℝ) (origin_nonneg : 0 ≤ originCost)
    (local_bounds : LayerRouteBounds plans price originCost boundaryCost)
    (bounded : ∀ i, (seeds i).routing.CostBounds price originCost boundaryCost) :
    (result plans seeds located).RouteBounds price originCost boundaryCost := by
  apply SweepState.run_routeBounds price originCost boundaryCost local_bounds
  refine ⟨?_, by simp [initial]⟩
  intro i incoming member
  have equal : incoming = PlannedArrival.initial (seeds i) (located i) := by simpa [initial] using member
  subst incoming
  refine ⟨bounded i, ?_⟩
  simpa [PlannedArrival.initial, SelectedLinkWalk.cost] using origin_nonneg

end BuyAtBulkTight.Spanner.LayerSweep
