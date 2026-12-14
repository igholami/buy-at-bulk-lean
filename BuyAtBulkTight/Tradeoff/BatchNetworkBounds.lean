import BuyAtBulkTight.Tradeoff.BatchNetwork

set_option autoImplicit false

namespace BuyAtBulkTight.Tradeoff
open Spanner
universe u v w

theorem startPacket_safeGrowth {Vertex : Type u} {Link : Type v} {Label : Type w}
    {links : LinkSystem Vertex Link} (g : ℝ) (current : Vertex) (label : Label)
    (mass : ℝ) (positive : 0 < mass) (incoming : List (PacketArrival links g Label 2 current))
    (safe : ∀ packet ∈ incoming, SafeGrowth g packet.packet.tree) :
    SafeGrowth g (PacketBoundary.startPacket current label mass positive incoming).tree := by
  cases incoming with
  | nil => trivial
  | cons head tail =>
    apply safeGrowth_free
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · trivial
    · exact safe _ (List.get_mem (head::tail) j)

namespace BatchNetwork
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) (g : ℝ) (hg : 1 < g)

theorem route_safeGrowth (depth : ℕ) (inherited : network.Arrivals (threshold := g) (depth+1))
    (safe : ∀ i, ∀ packet ∈ inherited i, SafeGrowth g packet.packet.tree) :
    ∀ i, ∀ packet ∈ route network g hg depth inherited i, SafeGrowth g packet.packet.tree := by
  apply network.push_packets depth _ (fun packet => SafeGrowth g packet.tree)
  apply BatchPacketLayer.outbound_safeGrowth (network.layer depth) g hg _ _
  intro i
  exact startPacket_safeGrowth g _ _ _ _ _
    (network.pull_packets depth inherited (fun packet => SafeGrowth g packet.tree) safe i)

theorem incoming_safeGrowth (fuel depth : ℕ) :
    ∀ i, ∀ packet ∈ incoming network g hg fuel depth i, SafeGrowth g packet.packet.tree := by
  induction fuel generalizing depth with
  | zero => simp [incoming]
  | succ fuel ih => exact route_safeGrowth network g hg depth _ (ih (depth+1))

theorem finish_safeGrowth (fuel : ℕ) (root : network.Level 0) :
    SafeGrowth g (finish network g hg fuel root).tree :=
  startPacket_safeGrowth g _ _ _ _ _ (incoming_safeGrowth network g hg fuel 0 root)

theorem route_costs (depth : ℕ) (inherited : network.Arrivals (threshold := g) (depth+1))
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : LayerRouteBounds (network.layer depth).plans price originCost boundaryCost)
    (exceptional_bound : ∀ i, ((network.layer depth).exceptionalExit i).cost price ≤ boundaryCost)
    (bounded : network.ArrivalCosts price originCost boundaryCost (depth+1) inherited) :
    network.ArrivalCosts price originCost boundaryCost depth (route network g hg depth inherited) := by
  apply network.push_costs depth _ price originCost boundaryCost
  exact BatchPacketLayer.outbound_routeBounds (network.layer depth) g hg _ _ price originCost boundaryCost
    origin_nonneg local_bounds exceptional_bound
    (network.seeds_costs depth inherited price originCost boundaryCost boundary_nonneg bounded)

theorem incoming_costs (fuel depth : ℕ) (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : ∀ d, LayerRouteBounds (network.layer d).plans price originCost boundaryCost)
    (exceptional_bound : ∀ d i, ((network.layer d).exceptionalExit i).cost price ≤ boundaryCost) :
    network.ArrivalCosts price originCost boundaryCost depth (incoming network g hg fuel depth) := by
  induction fuel generalizing depth with
  | zero => simp [LayerNetwork.ArrivalCosts, incoming]
  | succ fuel ih =>
    exact route_costs network g hg depth _ price originCost boundaryCost origin_nonneg boundary_nonneg
      (local_bounds depth) (exceptional_bound depth) (ih (depth+1))

theorem finish_costs (fuel : ℕ) (root : network.Level 0)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : ∀ d, LayerRouteBounds (network.layer d).plans price originCost boundaryCost)
    (exceptional_bound : ∀ d i, ((network.layer d).exceptionalExit i).cost price ≤ boundaryCost) :
    (finish network g hg fuel root).routing.CostBounds price originCost boundaryCost := by
  apply PacketBoundary.startPacket_costBounds _ _ _ _ _ price originCost boundaryCost boundary_nonneg
  · intro packet member
    exact (incoming_costs network g hg fuel 0 price originCost boundaryCost origin_nonneg boundary_nonneg
      local_bounds exceptional_bound root packet member).1
  · intro packet member
    exact (incoming_costs network g hg fuel 0 price originCost boundaryCost origin_nonneg boundary_nonneg
      local_bounds exceptional_bound root packet member).2

theorem finish_leaf_cost (fuel : ℕ) (root : network.Level 0)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : ∀ d, LayerRouteBounds (network.layer d).plans price originCost boundaryCost)
    (exceptional_bound : ∀ d i, ((network.layer d).exceptionalExit i).cost price ≤ boundaryCost)
    (terminal : (finish network g hg fuel root).tree.Leaf)
    (initial_one : (finish network g hg fuel root).tree.initialMass terminal = 1)
    (N : ℝ) (mass_le : (finish network g hg fuel root).tree.mass ≤ N) :
    ((finish network g hg fuel root).routing.toWalk terminal).cost price ≤
      2*originCost*(Real.log N/Real.log g) + boundaryCost*fuel := by
  let packet := finish network g hg fuel root
  have hc := packet.routing.cost_le price originCost boundaryCost
    (finish_costs network g hg fuel root price originCost boundaryCost origin_nonneg boundary_nonneg
      local_bounds exceptional_bound) terminal
  have hlog := changes_log_bound g hg packet.tree packet.routing.positive
    (finish_safeGrowth network g hg fuel root) terminal initial_one N mass_le
  have hh : (packet.tree.originHops g terminal : ℝ) ≤ 2*(changes g packet.tree terminal : ℝ) := by
    exact_mod_cast originHops_le_twice_changes g packet.tree terminal
  have hops : (packet.tree.originHops g terminal : ℝ) ≤ 2*(Real.log N/Real.log g) := by linarith
  have hf : (packet.tree.freeCount terminal : ℝ) ≤ fuel := by
    exact_mod_cast finish_freeBound network g hg fuel root terminal
  apply hc.trans
  have h := add_le_add (mul_le_mul_of_nonneg_left hops origin_nonneg)
    (mul_le_mul_of_nonneg_left hf boundary_nonneg)
  convert h using 1 <;> ring

#print axioms finish_safeGrowth
#print axioms finish_leaf_cost

end BatchNetwork
end BuyAtBulkTight.Tradeoff
