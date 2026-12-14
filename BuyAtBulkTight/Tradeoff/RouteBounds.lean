import BuyAtBulkTight.Tradeoff.GroupedInvariants

/-! Bounds for actual selected-link routes in a safe-growth packet. -/
noncomputable section
namespace BuyAtBulkTight.Tradeoff
open BuyAtBulkTight.Spanner
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
    {links : LinkSystem Vertex Link} {g : ℝ}

theorem packet_hops_bound (hg : 1 < g) (packet : RoutedPacket links g Label)
    (safe : SafeGrowth g packet.tree) (unit : ∀ leaf, packet.tree.initialMass leaf = 1)
    (N : ℝ) (hmass : packet.tree.mass ≤ N) (depth : ℕ) (hdepth : packet.FreeBound depth)
    (leaf : packet.tree.Leaf) :
    ((packet.routing.toWalk leaf).length : ℝ) ≤ 2 * Real.log N / Real.log g + 2 * depth := by
  have hc := changes_log_bound g hg packet.tree packet.routing.positive safe leaf (unit leaf) N hmass
  have ho : (packet.tree.originHops g leaf : ℝ) ≤ 2 * changes g packet.tree leaf := by
    exact_mod_cast originHops_le_twice_changes g packet.tree leaf
  have hd : (packet.tree.freeCount leaf : ℝ) ≤ depth := by exact_mod_cast hdepth leaf
  have hr : ((packet.routing.toWalk leaf).length : ℝ) ≤
      packet.tree.originHops g leaf + 2 * packet.tree.freeCount leaf := by
    exact_mod_cast packet.routing.length_le leaf
  have hbound : ((packet.routing.toWalk leaf).length : ℝ) ≤
      2 * (Real.log N / Real.log g) + 2 * depth := by linarith
  convert hbound using 1 <;> ring

theorem packet_cost_bound (hg : 1 < g) (packet : RoutedPacket links g Label)
    (safe : SafeGrowth g packet.tree) (unit : ∀ leaf, packet.tree.initialMass leaf = 1)
    (N : ℝ) (hmass : packet.tree.mass ≤ N) (depth : ℕ) (hdepth : packet.FreeBound depth)
    (price : Link → ℝ) (originCost boundaryCost : ℝ) (ho : 0 ≤ originCost) (hb : 0 ≤ boundaryCost)
    (hcost : packet.routing.CostBounds price originCost boundaryCost) (leaf : packet.tree.Leaf) :
    (packet.routing.toWalk leaf).cost price ≤
      2 * originCost * (Real.log N / Real.log g) + boundaryCost * depth := by
  have hc := changes_log_bound g hg packet.tree packet.routing.positive safe leaf (unit leaf) N hmass
  have hi : (packet.tree.originHops g leaf : ℝ) ≤ 2 * changes g packet.tree leaf := by
    exact_mod_cast originHops_le_twice_changes g packet.tree leaf
  have hhop : (packet.tree.originHops g leaf : ℝ) ≤ 2 * (Real.log N / Real.log g) := by linarith
  have hd : (packet.tree.freeCount leaf : ℝ) ≤ depth := by exact_mod_cast hdepth leaf
  have hm1 := mul_le_mul_of_nonneg_left hhop ho
  have hm2 := mul_le_mul_of_nonneg_left hd hb
  have hr := packet.routing.cost_le price originCost boundaryCost hcost leaf
  nlinarith

theorem packet_cost_four_eight (hg : 1 < g) (packet : RoutedPacket links g Label)
    (safe : SafeGrowth g packet.tree) (unit : ∀ leaf, packet.tree.initialMass leaf = 1)
    (N : ℝ) (hmass : packet.tree.mass ≤ N) (depth : ℕ) (hdepth : packet.FreeBound depth)
    (price : Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hcost : packet.routing.CostBounds price (4 * W) (8 * W)) (leaf : packet.tree.Leaf) :
    (packet.routing.toWalk leaf).cost price ≤
      (8 * (Real.log N / Real.log g) + 8 * depth) * W := by
  have hr := packet_cost_bound hg packet safe unit N hmass depth hdepth price (4 * W) (8 * W)
    (by positivity) (by positivity) hcost leaf
  convert hr using 1 <;> ring

end BuyAtBulkTight.Tradeoff
