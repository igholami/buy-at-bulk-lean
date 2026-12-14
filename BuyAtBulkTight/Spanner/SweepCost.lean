import BuyAtBulkTight.Spanner.SweepInvariant

set_option autoImplicit false

/-!
# Propagating geometric costs through the executed queue

An ordinary shortcut to another stop is charged by `originCost`. The final
shortcut, together with its preselected exceptional exit, is charged by
`boundaryCost`. In particular the final shortcut need not satisfy the
ordinary shortcut bound.
-/

namespace BuyAtBulkTight.Spanner
universe u v w

structure LayerRouteBounds {Vertex : Type u} {Link : Type v}
    {links : LinkSystem Vertex Link} {n : ℕ} (plans : LayerPlans links n)
    (price : Link → ℝ) (originCost boundaryCost : ℝ) : Prop where
  ordinary : ∀ plan origin current before,
    current.val + 1 < plans.length plan + 1 →
      price (plans.shortcut plan origin current before) ≤ originCost
  boundary : ∀ plan origin current before,
    ¬current.val + 1 < plans.length plan + 1 →
      price (plans.shortcut plan origin current before) + (plans.exitWalk plan).cost price ≤ boundaryCost

namespace PacketOnPlan
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n}
  {threshold : ℝ} {cluster : Fin n}

set_option backward.isDefEq.respectTransparency false in
theorem advance_cost (packet : PacketOnPlan links plans threshold Label cluster)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (bounds : LayerRouteBounds plans price originCost boundaryCost)
    (next : packet.current.val + 1 < plans.length packet.plan + 1) :
    (packet.advance next).arrival.cost price ≤ originCost := by
  simpa [advance, LayerPlans.shortcutWalk, LayerPlans.nextVertex, SelectedLinkWalk.cost] using
    bounds.ordinary packet.plan packet.origin packet.current packet.before next

set_option backward.isDefEq.respectTransparency false in
theorem exit_cost (packet : PacketOnPlan links plans threshold Label cluster)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (bounds : LayerRouteBounds plans price originCost boundaryCost)
    (last : ¬packet.current.val + 1 < plans.length packet.plan + 1) :
    (packet.exit last).arrival.cost price ≤ boundaryCost := by
  simpa [exit, LayerPlans.shortcutWalk, LayerPlans.nextVertex, SelectedLinkWalk.cost] using
    bounds.boundary packet.plan packet.origin packet.current packet.before last

end PacketOnPlan

namespace SweepState
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n} {threshold : ℝ}

def RouteBounds (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (state : SweepState links plans threshold Label) : Prop :=
  state.All
    (fun _ incoming => incoming.packet.routing.CostBounds price originCost boundaryCost ∧
      incoming.arrival.cost price ≤ originCost)
    (fun incoming => incoming.2.packet.routing.CostBounds price originCost boundaryCost ∧
      incoming.2.arrival.cost price ≤ boundaryCost)

theorem run_routeBounds (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (local_bounds : LayerRouteBounds plans price originCost boundaryCost)
    (initial : SweepState links plans threshold Label)
    (bounded : initial.RouteBounds price originCost boundaryCost) (k : ℕ) :
    (initial.run k).RouteBounds price originCost boundaryCost := by
  apply run_all _ _ ?_ ?_ initial bounded k
  · intro cluster m incoming good next
    refine ⟨?_, (PlannedArrival.merge incoming).advance_cost price originCost boundaryCost local_bounds next⟩
    exact RoutedPacket.mergeOrdinary_costBounds (fun i => (incoming i).incoming)
      price originCost boundaryCost (fun i => (good i).1) (fun i => (good i).2)
  · intro cluster m incoming good last
    refine ⟨?_, (PlannedArrival.merge incoming).exit_cost price originCost boundaryCost local_bounds last⟩
    exact RoutedPacket.mergeOrdinary_costBounds (fun i => (incoming i).incoming)
      price originCost boundaryCost (fun i => (good i).1) (fun i => (good i).2)

def FreeBound (depth : ℕ) (state : SweepState links plans threshold Label) : Prop :=
  state.All (fun _ incoming => incoming.packet.FreeBound depth)
    (fun incoming => incoming.2.packet.FreeBound depth)

theorem run_freeBound (depth : ℕ) (initial : SweepState links plans threshold Label)
    (bounded : initial.FreeBound depth) (k : ℕ) : (initial.run k).FreeBound depth := by
  apply run_all _ _ ?_ ?_ initial bounded k
  · intro cluster m incoming good next
    exact RoutedPacket.mergeOrdinary_freeBound (fun i => (incoming i).incoming) depth good
  · intro cluster m incoming good last
    exact RoutedPacket.mergeOrdinary_freeBound (fun i => (incoming i).incoming) depth good

end SweepState
namespace PacketArrival
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ} {allowance : ℕ} {current other : Vertex}

@[simp] theorem castCurrent_arrival_cost (equal : current = other)
    (incoming : PacketArrival links threshold Label allowance current) (price : Link → ℝ) :
    (incoming.castCurrent equal).arrival.cost price = incoming.arrival.cost price := by
  subst other
  rfl

end PacketArrival
end BuyAtBulkTight.Spanner
