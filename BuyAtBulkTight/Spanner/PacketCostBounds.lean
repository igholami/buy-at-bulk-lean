import BuyAtBulkTight.Spanner.PacketCost
import BuyAtBulkTight.Spanner.PacketBounds

set_option autoImplicit false

/-! # Complete weighted and unweighted costs of actual packet routes -/

namespace BuyAtBulkTight.Spanner.RoutedPacket
open scoped BigOperators goldenRatio
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ}

theorem cost_le_of_freeBound (packet : RoutedPacket links threshold Label)
    (price : Link → ℝ) (originCost boundaryCost : ℝ) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : packet.routing.CostBounds price originCost boundaryCost)
    (depth : ℕ) (bound : packet.FreeBound depth) (terminal : packet.tree.Leaf) :
    (packet.routing.toWalk terminal).cost price ≤
      originCost * (packet.tree.originHops threshold terminal : ℝ) + boundaryCost * depth := by
  have free : (packet.tree.freeCount terminal : ℝ) ≤ depth := by exact_mod_cast bound terminal
  exact (packet.routing.cost_le price originCost boundaryCost local_bounds terminal).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left free boundary_nonneg))

theorem golden_cost_le (packet : RoutedPacket links φ Label)
    (unitMass : ∀ terminal, packet.tree.initialMass terminal = 1)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : packet.routing.CostBounds price originCost boundaryCost)
    (depth : ℕ) (bound : packet.FreeBound depth) (terminal : packet.tree.Leaf) :
    (packet.routing.toWalk terminal).cost price ≤
      originCost * (Real.log (Fintype.card packet.tree.Leaf) / Real.log φ) + boundaryCost * depth := by
  have count := packet.tree.unit_originHops_le_log_card unitMass terminal packet.routing.positive
  exact (packet.cost_le_of_freeBound price originCost boundaryCost boundary_nonneg local_bounds depth bound terminal).trans
    (add_le_add (mul_le_mul_of_nonneg_left count origin_nonneg) (le_refl _))

theorem binary_cost_le_log_ratio (packet : RoutedPacket links 2 Label)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : packet.routing.CostBounds price originCost boundaryCost)
    (depth : ℕ) (bound : packet.FreeBound depth) (terminal : packet.tree.Leaf) :
    (packet.routing.toWalk terminal).cost price ≤
      originCost * (2 * (Real.log (packet.tree.mass / packet.tree.initialMass terminal) / Real.log 2)) +
        boundaryCost * depth := by
  have count := packet.tree.originHops_two_le_log_ratio packet.routing.positive terminal
  exact (packet.cost_le_of_freeBound price originCost boundaryCost boundary_nonneg local_bounds depth bound terminal).trans
    (add_le_add (mul_le_mul_of_nonneg_left count origin_nonneg) (le_refl _))

theorem weighted_cost_le (packet : RoutedPacket links 2 Label)
    (weight : packet.tree.Leaf → ℝ) (weight_nonneg : ∀ terminal, 0 ≤ weight terminal)
    (subweight : ∀ terminal, weight terminal ≤ packet.tree.initialMass terminal)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : packet.routing.CostBounds price originCost boundaryCost)
    (depth : ℕ) (bound : packet.FreeBound depth) :
    (∑ terminal, weight terminal * (packet.routing.toWalk terminal).cost price) ≤
      originCost * (packet.tree.mass * (Real.log (Fintype.card packet.tree.Leaf) / Real.log 2)) +
        boundaryCost * depth * Meeting.total weight := by
  have termwise := Finset.sum_le_sum (fun terminal (_ : terminal ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left
      (packet.cost_le_of_freeBound price originCost boundaryCost boundary_nonneg local_bounds depth bound terminal)
      (weight_nonneg terminal))
  have entropy := packet.tree.subweights_hop_bound packet.routing.positive weight subweight
  have identity : (∑ terminal, weight terminal *
      (originCost * (packet.tree.originHops 2 terminal : ℝ) + boundaryCost * depth)) =
      originCost * (∑ terminal, weight terminal * (packet.tree.originHops 2 terminal : ℝ)) +
        boundaryCost * depth * Meeting.total weight := by
    simp only [mul_add, Finset.sum_add_distrib, Meeting.total, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro terminal _ <;> ring
  rw [identity] at termwise
  exact termwise.trans (add_le_add (mul_le_mul_of_nonneg_left entropy origin_nonneg) (le_refl _))

end BuyAtBulkTight.Spanner.RoutedPacket
