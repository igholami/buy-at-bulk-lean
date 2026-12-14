import BuyAtBulkTight.Tradeoff.BatchLayer
import BuyAtBulkTight.Spanner.PacketLayer

set_option autoImplicit false

/-! Actual ordinary and exceptional outputs of a complete tradeoff layer. -/
namespace BuyAtBulkTight.Tradeoff.BatchPacketLayer
open Spanner
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n e p : ℕ}
  (layer : PacketLayer links n e p) (g : ℝ) (hg : 1 < g)

noncomputable def ordinaryResult (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i) : SweepState links layer.plans g Label :=
  BatchLayer.result layer.plans g hg (fun i => seeds (.inl i)) (fun i => located (.inl i))

noncomputable def ordinaryOutputs (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i) :
    List ((i : Fin p) × PacketArrival links g Label 2 (layer.previousNode i)) :=
  (ordinaryResult layer g hg seeds located).finished.map fun incoming =>
    ⟨layer.planTarget incoming.1, incoming.2.castCurrent (layer.planTarget_eq incoming.1)⟩

noncomputable def outputs (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i) :
    List ((i : Fin p) × PacketArrival links g Label 2 (layer.previousNode i)) :=
  ordinaryOutputs layer g hg seeds located ++
    List.ofFn (fun i : Fin e => ⟨layer.exceptionalTarget i, layer.exceptionalArrival seeds located i⟩)

noncomputable def outbound (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i) :
    (i : Fin p) → List (PacketArrival links g Label 2 (layer.previousNode i)) :=
  IndexedPackets.distribute (outputs layer g hg seeds located)

theorem outbound_tokens (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i) :
    (∑ i, ((outbound layer g hg seeds located i).map (fun incoming => incoming.packet.tokens)).sum) =
      ∑ i, (seeds i).tokens := by
  rw [outbound, IndexedPackets.total_distribute]
  simp only [outputs, List.map_append, List.sum_append, ordinaryOutputs, List.map_map,
    Function.comp_def, PacketArrival.castCurrent_packet, ordinaryResult]
  rw [BatchLayer.result_tokens]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, PacketLayer.exceptionalArrival]
  rw [Fintype.sum_sum_type]

theorem outbound_all (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i)
    (pred : ∀ i, PacketArrival links g Label 2 (layer.previousNode i) → Prop)
    (ordinary : ∀ incoming ∈ (ordinaryResult layer g hg seeds located).finished,
      pred (layer.planTarget incoming.1) (incoming.2.castCurrent (layer.planTarget_eq incoming.1)))
    (exceptional : ∀ i, pred (layer.exceptionalTarget i) (layer.exceptionalArrival seeds located i)) :
    ∀ i, ∀ incoming ∈ outbound layer g hg seeds located i, pred i incoming := by
  intro i incoming member
  have present := (IndexedPackets.mem_distribute (outputs layer g hg seeds located) i incoming).mp member
  rcases List.mem_append.mp present with present | present
  · rcases List.mem_map.mp present with ⟨old, old_member, equality⟩
    have good := ordinary old old_member
    change (fun out : (j : Fin p) × PacketArrival links g Label 2 (layer.previousNode j) =>
      pred out.1 out.2) ⟨i,incoming⟩
    rw [← equality]
    exact good
  · rcases List.mem_ofFn.mp present with ⟨index,equality⟩
    change (fun out : (j : Fin p) × PacketArrival links g Label 2 (layer.previousNode j) =>
      pred out.1 out.2) ⟨i,incoming⟩
    rw [← equality]
    exact exceptional index

theorem outbound_usesOnly (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i) (base : Finset Link)
    (preselected : layer.preselected ⊆ base) (supported : ∀ i, (seeds i).UsesOnly base) :
    ∀ i, ∀ incoming ∈ outbound layer g hg seeds located i,
      incoming.UsesOnly ((ordinaryResult layer g hg seeds located).selected base) := by
  apply outbound_all layer g hg seeds located
  · intro incoming member
    have good := BatchLayer.result_usesOnly layer.plans g hg (fun i => seeds (.inl i))
      (fun i => located (.inl i)) base (layer.plan_preselected.trans preselected) (fun i => supported (.inl i))
    exact incoming.2.castCurrent_usesOnly (layer.planTarget_eq incoming.1) _ (good.2 incoming member)
  · intro i
    apply (layer.exceptionalArrival seeds located i).usesOnly_mono
      (layer.exceptionalArrival_usesOnly seeds located base preselected supported i)
    classical
    exact Finset.subset_union_left

theorem outbound_freeBound (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i) (depth : ℕ)
    (bounded : ∀ i, (seeds i).FreeBound depth) :
    ∀ i, ∀ incoming ∈ outbound layer g hg seeds located i, incoming.packet.FreeBound depth := by
  apply outbound_all layer g hg seeds located
  · intro incoming member
    have good := BatchLayer.result_freeBound layer.plans g hg (fun i => seeds (.inl i))
      (fun i => located (.inl i)) depth (fun i => bounded (.inl i))
    simpa only [PacketArrival.castCurrent_packet] using good.2 incoming member
  · intro i
    exact bounded (.inr i)

theorem outbound_safeGrowth (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i) (safe : ∀ i, SafeGrowth g (seeds i).tree) :
    ∀ i, ∀ incoming ∈ outbound layer g hg seeds located i, SafeGrowth g incoming.packet.tree := by
  apply outbound_all layer g hg seeds located
  · intro incoming member
    have good := BatchLayer.result_safeGrowth layer.plans g hg (fun i => seeds (.inl i))
      (fun i => located (.inl i)) (fun i => safe (.inl i))
    simpa only [PacketArrival.castCurrent_packet] using good.2 incoming member
  · intro i
    exact safe (.inr i)

theorem outbound_routeBounds (seeds : Fin n ⊕ Fin e → RoutedPacket links g Label)
    (located : ∀ i, (seeds i).origin = layer.node i)
    (price : Link → ℝ) (originCost boundaryCost : ℝ) (origin_nonneg : 0 ≤ originCost)
    (local_bounds : LayerRouteBounds layer.plans price originCost boundaryCost)
    (exceptional_bound : ∀ i, (layer.exceptionalExit i).cost price ≤ boundaryCost)
    (bounded : ∀ i, (seeds i).routing.CostBounds price originCost boundaryCost) :
    ∀ i, ∀ incoming ∈ outbound layer g hg seeds located i,
      incoming.packet.routing.CostBounds price originCost boundaryCost ∧
        incoming.arrival.cost price ≤ boundaryCost := by
  apply outbound_all layer g hg seeds located
  · intro incoming member
    have good := BatchLayer.result_routeBounds layer.plans g hg (fun i => seeds (.inl i))
      (fun i => located (.inl i)) price originCost boundaryCost origin_nonneg local_bounds
      (fun i => bounded (.inl i))
    exact PacketLayer.reindex_routeBounds (layer.planTarget_eq incoming.1) incoming.2 price originCost boundaryCost
      (good.2 incoming member)
  · intro i
    exact ⟨bounded (.inr i), (layer.exceptionalArrival_cost seeds located price i).le.trans (exceptional_bound i)⟩

end BuyAtBulkTight.Tradeoff.BatchPacketLayer
