import BuyAtBulkTight.Spanner.PacketRouting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

/-!
# Labeled packets and lossless packet mergers

A token records an original label, its source cluster, and its initial mass.
The multiset of tokens is preserved exactly by both ordinary and boundary
mergers. In particular, repeated sources and repeated labels are not silently
identified. The routing history is constructed by the local meeting rule.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v w

structure RoutedPacket {Vertex : Type u} {Link : Type v}
    (links : LinkSystem Vertex Link) (threshold : ℝ) (Label : Type w) where
  tree : MergeTree
  origin : Vertex
  routing : PacketRouting links threshold tree origin
  label : tree.Leaf → Label

namespace RoutedPacket
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ}

def singleton (vertex : Vertex) (label : Label) (mass : ℝ) (positive : 0 < mass) :
    RoutedPacket links threshold Label :=
  ⟨.leaf mass, vertex, .leaf vertex mass positive, fun _ => label⟩

noncomputable def token (packet : RoutedPacket links threshold Label) (terminal : packet.tree.Leaf) :
    Label × Vertex × ℝ :=
  (packet.label terminal, packet.routing.source terminal, packet.tree.initialMass terminal)

noncomputable def tokens (packet : RoutedPacket links threshold Label) :
    Multiset (Label × Vertex × ℝ) :=
  ∑ terminal, {packet.token terminal}

theorem mem_tokens (packet : RoutedPacket links threshold Label) (token : Label × Vertex × ℝ) :
    token ∈ packet.tokens ↔ ∃ terminal, packet.token terminal = token := by
  classical
  simp [tokens, Multiset.mem_sum, eq_comm]

theorem mass_pos (packet : RoutedPacket links threshold Label) : 0 < packet.tree.mass :=
  packet.tree.mass_pos packet.routing.positive

def UsesOnly (selected : Finset Link) (packet : RoutedPacket links threshold Label) : Prop :=
  packet.routing.UsesOnly selected

theorem usesOnly_mono (packet : RoutedPacket links threshold Label)
    {selected larger : Finset Link} (supported : packet.UsesOnly selected)
    (subset : selected ⊆ larger) : packet.UsesOnly larger :=
  packet.routing.usesOnly_mono supported subset

end RoutedPacket

structure PacketArrival {Vertex : Type u} {Link : Type v}
    (links : LinkSystem Vertex Link) (threshold : ℝ) (Label : Type w)
    (allowance : ℕ) (current : Vertex) where
  packet : RoutedPacket links threshold Label
  arrival : SelectedLinkWalk links packet.origin current
  short : arrival.length ≤ allowance

namespace PacketArrival
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ} {allowance : ℕ} {current : Vertex}

def UsesOnly (selected : Finset Link)
    (incoming : PacketArrival links threshold Label allowance current) : Prop :=
  incoming.packet.UsesOnly selected ∧ incoming.arrival.UsesOnly selected

theorem usesOnly_mono (incoming : PacketArrival links threshold Label allowance current)
    {selected larger : Finset Link} (supported : incoming.UsesOnly selected)
    (subset : selected ⊆ larger) : incoming.UsesOnly larger :=
  ⟨incoming.packet.usesOnly_mono supported.1 subset,
    SelectedLinkWalk.usesOnly_mono supported.2 subset⟩

end PacketArrival

namespace RoutedPacket
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ} {n : ℕ} {current : Vertex}

abbrev arrivalTrees (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current) :
    Fin (n + 1) → MergeTree := fun i => (incoming i).packet.tree

noncomputable def mergedOrigin
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current) : Vertex := by
  classical
  exact if packetRestart threshold (arrivalTrees incoming) then current
    else (incoming (packetWinner (arrivalTrees incoming))).packet.origin

noncomputable def ordinaryRouting
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current) :
    PacketRouting links threshold (.merge n (arrivalTrees incoming) false)
      (mergedOrigin incoming) := by
  classical
  by_cases restart : packetRestart threshold (arrivalTrees incoming)
  · exact (PacketRouting.restart (arrivalTrees incoming) (fun i => (incoming i).packet.origin) current
      (fun i => (incoming i).packet.routing) (fun i => (incoming i).arrival)
      (fun i => (incoming i).short) restart).castOrigin (by simp [mergedOrigin, restart])
  · exact (PacketRouting.retain (arrivalTrees incoming) (fun i => (incoming i).packet.origin) current
      (fun i => (incoming i).packet.routing) (fun i => (incoming i).arrival)
      (fun i => (incoming i).short) restart).castOrigin (by simp [mergedOrigin, restart])

noncomputable def mergeOrdinary
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current) :
    RoutedPacket links threshold Label where
  tree := .merge n (arrivalTrees incoming) false
  origin := mergedOrigin incoming
  routing := ordinaryRouting incoming
  label := fun ⟨i, terminal⟩ => (incoming i).packet.label terminal

@[simp] theorem ordinaryRouting_source
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current)
    (i : Fin (n + 1)) (terminal : (incoming i).packet.tree.Leaf) :
    (ordinaryRouting incoming).source ⟨i, terminal⟩ =
      (incoming i).packet.routing.source terminal := by
  classical
  by_cases restart : packetRestart threshold (arrivalTrees incoming)
  · simp only [ordinaryRouting, dite_eq_left restart]
    exact PacketRouting.source_castOrigin (T := .merge n (arrivalTrees incoming) false) _ _ ⟨i, terminal⟩
  · simp only [ordinaryRouting, dite_eq_right restart]
    exact PacketRouting.source_castOrigin (T := .merge n (arrivalTrees incoming) false) _ _ ⟨i, terminal⟩

@[simp] theorem mergeOrdinary_token
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current)
    (i : Fin (n + 1)) (terminal : (incoming i).packet.tree.Leaf) :
    (mergeOrdinary incoming).token ⟨i, terminal⟩ = (incoming i).packet.token terminal := by
  change (_, (ordinaryRouting incoming).source ⟨i, terminal⟩, _) = _
  rw [ordinaryRouting_source]
  rfl

theorem mergeOrdinary_tokens
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current) :
    (mergeOrdinary incoming).tokens = ∑ i, (incoming i).packet.tokens := by
  classical
  change (∑ terminal : (i : Fin (n + 1)) × (arrivalTrees incoming i).Leaf,
    {(mergeOrdinary incoming).token terminal}) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro terminal _
  exact congrArg (fun token => ({token} : Multiset (Label × Vertex × ℝ)))
    (mergeOrdinary_token incoming i terminal)

@[simp] theorem mergeOrdinary_mass
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current) :
    (mergeOrdinary incoming).tree.mass = ∑ i, (incoming i).packet.tree.mass := rfl

@[simp] theorem mergeOrdinary_leafCount
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current) :
    Fintype.card (mergeOrdinary incoming).tree.Leaf =
      ∑ i, Fintype.card (incoming i).packet.tree.Leaf := by
  change Fintype.card ((i : Fin (n + 1)) × (arrivalTrees incoming i).Leaf) = _
  rw [Fintype.card_sigma]

theorem mergeOrdinary_usesOnly
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current)
    (selected : Finset Link) (supported : ∀ i, (incoming i).UsesOnly selected) :
    (mergeOrdinary incoming).UsesOnly selected := by
  classical
  by_cases restart : packetRestart threshold (arrivalTrees incoming)
  · simpa [UsesOnly, mergeOrdinary, ordinaryRouting, restart, PacketRouting.UsesOnly]
      using And.intro (fun i => (supported i).1) (fun i => (supported i).2)
  · simpa [UsesOnly, mergeOrdinary, ordinaryRouting, restart, PacketRouting.UsesOnly]
      using And.intro (fun i => (supported i).1) (fun i => (supported i).2)

noncomputable def mergeBoundary
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 2 current) :
    RoutedPacket links threshold Label where
  tree := .merge n (fun i => (incoming i).packet.tree) true
  origin := current
  routing := .boundary _ (fun i => (incoming i).packet.origin) current
    (fun i => (incoming i).packet.routing) (fun i => (incoming i).arrival)
    (fun i => (incoming i).short)
  label := fun ⟨i, terminal⟩ => (incoming i).packet.label terminal

@[simp] theorem mergeBoundary_token
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 2 current)
    (i : Fin (n + 1)) (terminal : (incoming i).packet.tree.Leaf) :
    (mergeBoundary incoming).token ⟨i, terminal⟩ = (incoming i).packet.token terminal := rfl

theorem mergeBoundary_tokens
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 2 current) :
    (mergeBoundary incoming).tokens = ∑ i, (incoming i).packet.tokens := by
  classical
  change (∑ terminal : (i : Fin (n + 1)) × (incoming i).packet.tree.Leaf,
    {(mergeBoundary incoming).token terminal}) = _
  rw [Fintype.sum_sigma]
  simp only [mergeBoundary_token, tokens]

@[simp] theorem mergeBoundary_mass
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 2 current) :
    (mergeBoundary incoming).tree.mass = ∑ i, (incoming i).packet.tree.mass := rfl

@[simp] theorem mergeBoundary_leafCount
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 2 current) :
    Fintype.card (mergeBoundary incoming).tree.Leaf =
      ∑ i, Fintype.card (incoming i).packet.tree.Leaf := by
  change Fintype.card ((i : Fin (n + 1)) × (incoming i).packet.tree.Leaf) = _
  rw [Fintype.card_sigma]

theorem mergeBoundary_usesOnly
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 2 current)
    (selected : Finset Link) (supported : ∀ i, (incoming i).UsesOnly selected) :
    (mergeBoundary incoming).UsesOnly selected :=
  ⟨fun i => (supported i).1, fun i => (supported i).2⟩

end RoutedPacket
end BuyAtBulkTight.Spanner
