import BuyAtBulkTight.Spanner.PacketSweep
import BuyAtBulkTight.Spanner.Padding

set_option autoImplicit false

/-! # Constructed routes and layer-boundary counts -/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators goldenRatio
universe u v w

namespace RoutedPacket
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ}

def FreeBound (packet : RoutedPacket links threshold Label) (depth : ℕ) : Prop :=
  ∀ terminal : packet.tree.Leaf, packet.tree.freeCount terminal ≤ depth

theorem singleton_freeBound (vertex : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (depth : ℕ) : (singleton (threshold := threshold) (links := links) vertex label mass positive).FreeBound depth :=
  fun _ => Nat.zero_le depth

theorem mergeOrdinary_freeBound {n : ℕ} {current : Vertex}
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current)
    (depth : ℕ) (bounded : ∀ i, (incoming i).packet.FreeBound depth) :
    (mergeOrdinary incoming).FreeBound depth := by
  rintro ⟨i, terminal⟩
  simpa [mergeOrdinary, MergeTree.freeCount] using bounded i terminal

theorem mergeBoundary_freeBound {n : ℕ} {current : Vertex}
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 2 current)
    (depth : ℕ) (bounded : ∀ i, (incoming i).packet.FreeBound depth) :
    (mergeBoundary incoming).FreeBound (depth + 1) := by
  rintro ⟨i, terminal⟩
  exact Nat.add_le_add_right (bounded i terminal) 1

theorem golden_route_le (packet : RoutedPacket links φ Label)
    (unitMass : ∀ terminal : packet.tree.Leaf, packet.tree.initialMass terminal = 1)
    (depth : ℕ) (bounded : packet.FreeBound depth) (terminal : packet.tree.Leaf) :
    ((packet.routing.toWalk terminal).length : ℝ) ≤
      Real.log (Fintype.card packet.tree.Leaf) / Real.log φ + 2 * depth := by
  have count := packet.tree.unit_originHops_le_log_card unitMass terminal packet.routing.positive
  have route := packet.routing.length_le terminal
  have upper : (packet.routing.toWalk terminal).length ≤
      packet.tree.originHops φ terminal + 2 * depth :=
    route.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (bounded terminal)) _)
  have casted : ((packet.routing.toWalk terminal).length : ℝ) ≤
      (packet.tree.originHops φ terminal : ℝ) + 2 * depth := by exact_mod_cast upper
  linarith

end RoutedPacket

namespace PacketArrival
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ} {allowance : ℕ} {current : Vertex}

noncomputable def toWalk (incoming : PacketArrival links threshold Label allowance current)
    (terminal : incoming.packet.tree.Leaf) :
    SelectedLinkWalk links (incoming.packet.routing.source terminal) current :=
  (incoming.packet.routing.toWalk terminal).append incoming.arrival

theorem toWalk_length (incoming : PacketArrival links threshold Label allowance current)
    (terminal : incoming.packet.tree.Leaf) :
    (incoming.toWalk terminal).length ≤ incoming.packet.tree.originHops threshold terminal +
      2 * incoming.packet.tree.freeCount terminal + allowance := by
  rw [toWalk, SelectedLinkWalk.length_append]
  exact Nat.add_le_add (incoming.packet.routing.length_le terminal) incoming.short

theorem toWalk_usesOnly (incoming : PacketArrival links threshold Label allowance current)
    (selected : Finset Link) (supported : incoming.UsesOnly selected)
    (terminal : incoming.packet.tree.Leaf) :
    (incoming.toWalk terminal).UsesOnly selected :=
  SelectedLinkWalk.usesOnly_append
    (incoming.packet.routing.toWalk_usesOnly selected supported.1 terminal) supported.2

def castCurrent {other : Vertex} (equal : current = other)
    (incoming : PacketArrival links threshold Label allowance current) :
    PacketArrival links threshold Label allowance other := equal ▸ incoming

@[simp] theorem castCurrent_packet {other : Vertex} (equal : current = other)
    (incoming : PacketArrival links threshold Label allowance current) :
    (incoming.castCurrent equal).packet = incoming.packet := by
  subst other
  rfl

theorem castCurrent_usesOnly {other : Vertex} (equal : current = other)
    (incoming : PacketArrival links threshold Label allowance current)
    (selected : Finset Link) (supported : incoming.UsesOnly selected) :
    (incoming.castCurrent equal).UsesOnly selected := by
  subst other
  exact supported

end PacketArrival
end BuyAtBulkTight.Spanner
