import BuyAtBulkTight.Spanner.NetworkSupport
import BuyAtBulkTight.Spanner.PacketCostBounds

set_option autoImplicit false

/-! # Geometric route costs throughout all layers of a ball -/

namespace BuyAtBulkTight.Spanner.LayerNetwork
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) {threshold : ℝ}

def ArrivalCosts (price : Link → ℝ) (originCost boundaryCost : ℝ) (depth : ℕ)
    (incoming : network.Arrivals (threshold := threshold) depth) : Prop :=
  ∀ i, ∀ packet ∈ incoming i,
    packet.packet.routing.CostBounds price originCost boundaryCost ∧ packet.arrival.cost price ≤ boundaryCost

theorem pull_costs (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (bounded : network.ArrivalCosts price originCost boundaryCost (depth + 1) inherited) :
    ∀ i, ∀ packet ∈ network.pull depth inherited i,
      packet.packet.routing.CostBounds price originCost boundaryCost ∧ packet.arrival.cost price ≤ boundaryCost := by
  intro i packet member
  rcases List.mem_map.mp member with ⟨old, present, rfl⟩
  exact PacketLayer.reindex_routeBounds _ old price originCost boundaryCost (bounded _ old present)

theorem push_costs (depth : ℕ)
    (outbound : (i : Fin (network.previousCount depth)) →
      List (PacketArrival links threshold Label 2 ((network.layer depth).previousNode i)))
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (bounded : ∀ i, ∀ packet ∈ outbound i,
      packet.packet.routing.CostBounds price originCost boundaryCost ∧ packet.arrival.cost price ≤ boundaryCost) :
    network.ArrivalCosts price originCost boundaryCost depth (network.push depth outbound) := by
  intro i packet member
  rcases List.mem_map.mp member with ⟨old, present, rfl⟩
  exact PacketLayer.reindex_routeBounds _ old price originCost boundaryCost (bounded _ old present)

theorem seeds_costs (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (price : Link → ℝ) (originCost boundaryCost : ℝ) (boundary_nonneg : 0 ≤ boundaryCost)
    (bounded : network.ArrivalCosts price originCost boundaryCost (depth + 1) inherited) :
    ∀ i, (network.seeds depth inherited i).routing.CostBounds price originCost boundaryCost := by
  intro i
  apply PacketBoundary.startPacket_costBounds _ _ _ _ _ price originCost boundaryCost boundary_nonneg
  · intro packet member
    exact (network.pull_costs depth inherited price originCost boundaryCost bounded i packet member).1
  · intro packet member
    exact (network.pull_costs depth inherited price originCost boundaryCost bounded i packet member).2

theorem route_costs (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : LayerRouteBounds (network.layer depth).plans price originCost boundaryCost)
    (exceptional_bound : ∀ i, ((network.layer depth).exceptionalExit i).cost price ≤ boundaryCost)
    (bounded : network.ArrivalCosts price originCost boundaryCost (depth + 1) inherited) :
    network.ArrivalCosts price originCost boundaryCost depth (network.route depth inherited) := by
  apply network.push_costs depth _ price originCost boundaryCost
  exact (network.layer depth).outbound_routeBounds _ _ price originCost boundaryCost origin_nonneg
    local_bounds exceptional_bound (network.seeds_costs depth inherited price originCost boundaryCost boundary_nonneg bounded)

theorem incoming_costs (fuel depth : ℕ) (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : ∀ d, LayerRouteBounds (network.layer d).plans price originCost boundaryCost)
    (exceptional_bound : ∀ d i, ((network.layer d).exceptionalExit i).cost price ≤ boundaryCost) :
    network.ArrivalCosts price originCost boundaryCost depth (network.incoming (threshold := threshold) fuel depth) := by
  induction fuel generalizing depth with
  | zero => simp [ArrivalCosts, incoming]
  | succ fuel ih =>
      exact network.route_costs depth _ price originCost boundaryCost origin_nonneg boundary_nonneg
        (local_bounds depth) (exceptional_bound depth) (ih (depth + 1))

theorem finish_costs (fuel : ℕ) (root : network.Level 0)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : ∀ d, LayerRouteBounds (network.layer d).plans price originCost boundaryCost)
    (exceptional_bound : ∀ d i, ((network.layer d).exceptionalExit i).cost price ≤ boundaryCost) :
    (network.finish (threshold := threshold) fuel root).routing.CostBounds price originCost boundaryCost := by
  apply PacketBoundary.startPacket_costBounds _ _ _ _ _ price originCost boundaryCost boundary_nonneg
  · intro packet member
    exact (network.incoming_costs fuel 0 price originCost boundaryCost origin_nonneg boundary_nonneg
      local_bounds exceptional_bound root packet member).1
  · intro packet member
    exact (network.incoming_costs fuel 0 price originCost boundaryCost origin_nonneg boundary_nonneg
      local_bounds exceptional_bound root packet member).2

end BuyAtBulkTight.Spanner.LayerNetwork
