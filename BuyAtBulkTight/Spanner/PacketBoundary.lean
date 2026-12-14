import BuyAtBulkTight.Spanner.IndexedPackets
import BuyAtBulkTight.Spanner.PacketBounds
import BuyAtBulkTight.Spanner.PacketCost

set_option autoImplicit false

/-!
# Retaining mass at a layer boundary

`startPacket` joins the new cluster's initial packet with all packets arriving
from deeper layers. It keeps their complete trees and original tokens. When
there is no arrival, it leaves the fresh singleton unchanged.
-/

namespace BuyAtBulkTight.Spanner.PacketBoundary
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ}

def freshArrival (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass) :
    PacketArrival links threshold Label 2 current where
  packet := RoutedPacket.singleton current label mass positive
  arrival := .nil current
  short := by simp [SelectedLinkWalk.length]

noncomputable def startPacket (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold Label 2 current)) : RoutedPacket links threshold Label :=
  match incoming with
  | [] => RoutedPacket.singleton current label mass positive
  | _ :: _ => RoutedPacket.mergeBoundary
      (IndexedPackets.nonemptyFamily (freshArrival current label mass positive) incoming)

@[simp] theorem startPacket_origin (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold Label 2 current)) :
    (startPacket current label mass positive incoming).origin = current := by
  cases incoming <;> rfl

theorem singleton_tokens (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass) :
    (RoutedPacket.singleton (links := links) (threshold := threshold) current label mass positive).tokens =
      {(label, current, mass)} := by
  change (∑ _ : PUnit, ({(label, current, mass)} : Multiset (Label × Vertex × ℝ))) = _
  simp

theorem startPacket_tokens (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold Label 2 current)) :
    (startPacket current label mass positive incoming).tokens =
      {(label, current, mass)} + (incoming.map (fun incoming => incoming.packet.tokens)).sum := by
  cases incoming with
  | nil => simpa [startPacket] using singleton_tokens (links := links) (threshold := threshold) current label mass positive
  | cons head tail =>
      rw [startPacket, RoutedPacket.mergeBoundary_tokens,
        IndexedPackets.sum_family (fun p : PacketArrival links threshold Label 2 current => p.packet.tokens)]
      rw [show (freshArrival (links := links) (threshold := threshold) current label mass positive).packet.tokens =
        {(label, current, mass)} from singleton_tokens current label mass positive]

theorem startPacket_mass (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold Label 2 current)) :
    (startPacket current label mass positive incoming).tree.mass =
      mass + (incoming.map (fun incoming => incoming.packet.tree.mass)).sum := by
  cases incoming with
  | nil => simp [startPacket, RoutedPacket.singleton, MergeTree.mass]
  | cons head tail =>
      rw [startPacket, RoutedPacket.mergeBoundary_mass,
        IndexedPackets.sum_family (fun p : PacketArrival links threshold Label 2 current => p.packet.tree.mass)]
      rfl

theorem startPacket_leafCount (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold Label 2 current)) :
    Fintype.card (startPacket current label mass positive incoming).tree.Leaf =
      1 + (incoming.map (fun incoming => Fintype.card incoming.packet.tree.Leaf)).sum := by
  cases incoming with
  | nil => change Fintype.card PUnit = 1 + 0; simp
  | cons head tail =>
      rw [startPacket, RoutedPacket.mergeBoundary_leafCount,
        IndexedPackets.sum_family (fun p : PacketArrival links threshold Label 2 current => Fintype.card p.packet.tree.Leaf)]
      change Fintype.card PUnit + _ = 1 + _
      simp

theorem startPacket_usesOnly (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold Label 2 current))
    (selected : Finset Link) (supported : ∀ packet ∈ incoming, packet.UsesOnly selected) :
    (startPacket current label mass positive incoming).UsesOnly selected := by
  cases incoming with
  | nil => trivial
  | cons head tail =>
      apply RoutedPacket.mergeBoundary_usesOnly
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · refine ⟨trivial, ?_⟩
        intro link member
        simp [IndexedPackets.nonemptyFamily, freshArrival, SelectedLinkWalk.used] at member
      · exact supported _ (List.get_mem (head :: tail) j)

theorem startPacket_freeBound (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold Label 2 current)) (depth : ℕ)
    (bounded : ∀ packet ∈ incoming, packet.packet.FreeBound depth) :
    (startPacket current label mass positive incoming).FreeBound (depth + 1) := by
  cases incoming with
  | nil => exact RoutedPacket.singleton_freeBound current label mass positive (depth + 1)
  | cons head tail =>
      apply RoutedPacket.mergeBoundary_freeBound _ depth
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact RoutedPacket.singleton_freeBound current label mass positive depth
      · exact bounded _ (List.get_mem (head :: tail) j)

theorem startPacket_costBounds (current : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold Label 2 current))
    (price : Link → ℝ) (originCost boundaryCost : ℝ) (boundary_nonneg : 0 ≤ boundaryCost)
    (children : ∀ packet ∈ incoming, packet.packet.routing.CostBounds price originCost boundaryCost)
    (arrivals : ∀ packet ∈ incoming, packet.arrival.cost price ≤ boundaryCost) :
    (startPacket current label mass positive incoming).routing.CostBounds price originCost boundaryCost := by
  cases incoming with
  | nil => trivial
  | cons head tail =>
      apply RoutedPacket.mergeBoundary_costBounds
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · trivial
        · exact children _ (List.get_mem (head :: tail) j)
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact boundary_nonneg
        · exact arrivals _ (List.get_mem (head :: tail) j)

end BuyAtBulkTight.Spanner.PacketBoundary
