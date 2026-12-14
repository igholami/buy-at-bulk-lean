import BuyAtBulkTight.Tradeoff.BatchSweep
import BuyAtBulkTight.Tradeoff.GroupedInvariants
import BuyAtBulkTight.Spanner.LayerSweep

set_option autoImplicit false

/-!
# Running the concrete survivor rule through an ordinary layer

The initial objects are full inherited routed packets. The actual finite
meeting from Grouping is used at every cluster; no mass or routing history
is restarted when the layer begins.
-/

namespace BuyAtBulkTight.Tradeoff
open Spanner
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ}

noncomputable def survivorRule (plans : LayerPlans links n) (g : ℝ) (hg : 1 < g) :
    BatchRule links plans g Label (g^2) where
  cap_nonneg := sq_nonneg g
  meet := fun _ incoming => meet hg incoming
  tokens := fun _ incoming => meet_tokens hg incoming
  supported := fun _ incoming selected supported => meet_usesOnly hg incoming selected supported
  size := fun _ incoming => meet_length hg incoming

theorem survivorRule_run_safeGrowth (plans : LayerPlans links n) (g : ℝ) (hg : 1 < g)
    (initial : SweepState links plans g Label)
    (safe : initial.All (fun _ incoming => SafeGrowth g incoming.packet.tree)
      (fun incoming => SafeGrowth g incoming.2.packet.tree)) (k : ℕ) :
    ((survivorRule plans g hg).run initial k).All
      (fun _ incoming => SafeGrowth g incoming.packet.tree)
      (fun incoming => SafeGrowth g incoming.2.packet.tree) :=
  (survivorRule plans g hg).run_packet_property (fun packet => SafeGrowth g packet.tree)
    (fun _ incoming good => meet_safeGrowth hg incoming good) initial safe k

theorem survivorRule_run_freeBound (plans : LayerPlans links n) (g : ℝ) (hg : 1 < g)
    (depth : ℕ) (initial : SweepState links plans g Label)
    (bounded : initial.FreeBound depth) (k : ℕ) :
    ((survivorRule plans g hg).run initial k).FreeBound depth :=
  (survivorRule plans g hg).run_packet_property (fun packet => packet.FreeBound depth)
    (fun _ incoming good => meet_freeBound hg incoming depth good) initial bounded k

theorem survivorRule_run_routeBounds (plans : LayerPlans links n) (g : ℝ) (hg : 1 < g)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (local_bounds : LayerRouteBounds plans price originCost boundaryCost)
    (initial : SweepState links plans g Label)
    (bounded : initial.RouteBounds price originCost boundaryCost) (k : ℕ) :
    ((survivorRule plans g hg).run initial k).RouteBounds price originCost boundaryCost := by
  apply (survivorRule plans g hg).run_all _ _ ?_ ?_ initial bounded k
  · intro cluster incoming good packet member next
    refine ⟨?_, packet.advance_cost price originCost boundaryCost local_bounds next⟩
    exact meet_costBounds hg incoming price originCost boundaryCost
      (fun other ho => (good other ho).1) (fun other ho => (good other ho).2) packet member
  · intro cluster incoming good packet member last
    refine ⟨?_, packet.exit_cost price originCost boundaryCost local_bounds last⟩
    exact meet_costBounds hg incoming price originCost boundaryCost
      (fun other ho => (good other ho).1) (fun other ho => (good other ho).2) packet member

namespace BatchLayer
variable (plans : LayerPlans links n) (g : ℝ) (hg : 1 < g)
  (seeds : Fin n → RoutedPacket links g Label) (located : ∀ i, (seeds i).origin = plans.node i)

noncomputable def result : SweepState links plans g Label :=
  (survivorRule plans g hg).run (LayerSweep.initial plans seeds located) n

theorem result_tokens :
    ((result plans g hg seeds located).finished.map (fun incoming => incoming.2.packet.tokens)).sum =
      ∑ i, (seeds i).tokens :=
  ((survivorRule plans g hg).finished_tokens (LayerSweep.initial plans seeds located)).trans
    (LayerSweep.initial_measure plans RoutedPacket.tokens seeds located)

theorem result_pending_empty (cluster : Fin n) :
    (result plans g hg seeds located).pending cluster = [] :=
  (survivorRule plans g hg).run_finished _ cluster

theorem result_budget : (result plans g hg seeds located).spent ≤ g^2*(∑ i, plans.activity i) := by
  simpa [result, LayerSweep.initial, SweepState.spent] using
    (survivorRule plans g hg).run_budget (LayerSweep.initial plans seeds located)

theorem result_additional_cost (base : Finset Link) :
    (result plans g hg seeds located).additionalCost base ≤ g^2*(∑ i, plans.activity i) :=
  (survivorRule plans g hg).additional_cost_le (LayerSweep.initial plans seeds located) rfl base

theorem result_usesOnly (base : Finset Link) (exits : plans.preselected ⊆ base)
    (supported : ∀ i, (seeds i).UsesOnly base) :
    (result plans g hg seeds located).UsesOnly base := by
  apply (survivorRule plans g hg).run_usesOnly _ base exits
  refine ⟨?_, by simp [LayerSweep.initial]⟩
  intro i incoming member
  have equal : incoming = PlannedArrival.initial (seeds i) (located i) := by
    simpa [LayerSweep.initial] using member
  subst incoming
  simpa [LayerSweep.initial, SweepState.selected] using
    PlannedArrival.initial_usesOnly (seeds i) (located i) base (supported i)

theorem result_freeBound (depth : ℕ) (bounded : ∀ i, (seeds i).FreeBound depth) :
    (result plans g hg seeds located).FreeBound depth := by
  apply survivorRule_run_freeBound plans g hg depth
  refine ⟨?_, by simp [LayerSweep.initial]⟩
  intro i incoming member
  have equal : incoming = PlannedArrival.initial (seeds i) (located i) := by
    simpa [LayerSweep.initial] using member
  subst incoming
  exact bounded i

theorem result_safeGrowth (safe : ∀ i, SafeGrowth g (seeds i).tree) :
    (result plans g hg seeds located).All
      (fun _ incoming => SafeGrowth g incoming.packet.tree)
      (fun incoming => SafeGrowth g incoming.2.packet.tree) := by
  apply survivorRule_run_safeGrowth plans g hg
  refine ⟨?_, by simp [LayerSweep.initial]⟩
  intro i incoming member
  have equal : incoming = PlannedArrival.initial (seeds i) (located i) := by
    simpa [LayerSweep.initial] using member
  subst incoming
  exact safe i

theorem result_routeBounds (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (local_bounds : LayerRouteBounds plans price originCost boundaryCost)
    (bounded : ∀ i, (seeds i).routing.CostBounds price originCost boundaryCost) :
    (result plans g hg seeds located).RouteBounds price originCost boundaryCost := by
  apply survivorRule_run_routeBounds plans g hg price originCost boundaryCost local_bounds
  refine ⟨?_, by simp [LayerSweep.initial]⟩
  intro i incoming member
  have equal : incoming = PlannedArrival.initial (seeds i) (located i) := by
    simpa [LayerSweep.initial] using member
  subst incoming
  refine ⟨bounded i, ?_⟩
  simpa [PlannedArrival.initial, SelectedLinkWalk.cost] using origin_nonneg

theorem result_selected_property (P : Link → Prop)
    (shortcuts : ∀ plan origin current before, P (plans.shortcut plan origin current before))
    (base : Finset Link) (base_good : ∀ link ∈ base, P link) :
    ∀ link ∈ (result plans g hg seeds located).selected base, P link :=
  (survivorRule plans g hg).run_selected_property P
    (fun _ packet => shortcuts packet.plan packet.origin packet.current packet.before)
    (LayerSweep.initial plans seeds located) (by simp [LayerSweep.initial]) base base_good n

#print axioms result_tokens
#print axioms result_budget
#print axioms result_safeGrowth
#print axioms result_routeBounds

end BatchLayer
end BuyAtBulkTight.Tradeoff
