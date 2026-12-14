import BuyAtBulkTight.Spanner.LayerSweep

set_option autoImplicit false

/-!
# Routing one whole BFS layer

Ordinary clusters execute the finite activity-ordered queue. Exceptional
clusters use their preselected exits. Both kinds of output are reindexed and
actually distributed to the preceding layer. Every inherited packet tree is
kept in full.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v w z

structure PacketLayer {Vertex : Type u} {Link : Type v} (links : LinkSystem Vertex Link)
    (ordinaryCount exceptionalCount previousCount : ℕ) where
  plans : LayerPlans links ordinaryCount
  previousNode : Fin previousCount → Vertex
  planTarget : Fin ordinaryCount → Fin previousCount
  planTarget_eq : ∀ i, plans.exitTarget i = previousNode (planTarget i)
  exceptionalNode : Fin exceptionalCount → Vertex
  exceptionalTarget : Fin exceptionalCount → Fin previousCount
  exceptionalExit : ∀ i, SelectedLinkWalk links (exceptionalNode i) (previousNode (exceptionalTarget i))
  exceptional_short : ∀ i, (exceptionalExit i).length ≤ 1
  preselected : Finset Link
  plan_preselected : plans.preselected ⊆ preselected
  exceptional_supported : ∀ i, (exceptionalExit i).UsesOnly preselected

namespace PacketLayer
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n e p : ℕ} (layer : PacketLayer links n e p) {threshold : ℝ}

abbrev node : Fin n ⊕ Fin e → Vertex
  | .inl i => layer.plans.node i
  | .inr i => layer.exceptionalNode i

noncomputable def ordinaryResult (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) : SweepState links layer.plans threshold Label :=
  LayerSweep.result layer.plans (fun i => seeds (.inl i)) (fun i => located (.inl i))

noncomputable def exceptionalArrival (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) (i : Fin e) :
    PacketArrival links threshold Label 2 (layer.previousNode (layer.exceptionalTarget i)) where
  packet := seeds (.inr i)
  arrival := (layer.exceptionalExit i).cast (located (.inr i)).symm rfl
  short := (SelectedLinkWalk.length_cast _ _ _).le.trans
    ((layer.exceptional_short i).trans (by omega : 1 ≤ 2))

noncomputable def ordinaryOutputs (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) :
    List ((i : Fin p) × PacketArrival links threshold Label 2 (layer.previousNode i)) :=
  (layer.ordinaryResult seeds located).finished.map fun incoming =>
    ⟨layer.planTarget incoming.1, incoming.2.castCurrent (layer.planTarget_eq incoming.1)⟩

noncomputable def outputs (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) :
    List ((i : Fin p) × PacketArrival links threshold Label 2 (layer.previousNode i)) :=
  layer.ordinaryOutputs seeds located ++
    List.ofFn (fun i : Fin e => ⟨layer.exceptionalTarget i, layer.exceptionalArrival seeds located i⟩)

noncomputable def outbound (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) :
    (i : Fin p) → List (PacketArrival links threshold Label 2 (layer.previousNode i)) :=
  IndexedPackets.distribute (layer.outputs seeds located)

theorem outbound_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (merge_value : ∀ {cluster : Fin n} {m : ℕ}
      (incoming : Fin (m + 1) → PlannedArrival links layer.plans threshold Label cluster),
      value (PlannedArrival.merge incoming).packet = ∑ i, value (incoming i).packet)
    (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) :
    (∑ i, ((layer.outbound seeds located i).map (fun incoming => value incoming.packet)).sum) =
      ∑ i, value (seeds i) := by
  rw [outbound, IndexedPackets.total_distribute]
  simp only [outputs, List.map_append, List.sum_append, ordinaryOutputs, List.map_map,
    Function.comp_def, PacketArrival.castCurrent_packet, ordinaryResult]
  rw [LayerSweep.result_measure layer.plans value @merge_value]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, exceptionalArrival]
  rw [Fintype.sum_sum_type]

theorem outbound_all
    (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i)
    (pred : ∀ i, PacketArrival links threshold Label 2 (layer.previousNode i) → Prop)
    (ordinary : ∀ incoming ∈ (layer.ordinaryResult seeds located).finished,
      pred (layer.planTarget incoming.1) (incoming.2.castCurrent (layer.planTarget_eq incoming.1)))
    (exceptional : ∀ i, pred (layer.exceptionalTarget i) (layer.exceptionalArrival seeds located i)) :
    ∀ i, ∀ incoming ∈ layer.outbound seeds located i, pred i incoming := by
  intro i incoming member
  have present := (IndexedPackets.mem_distribute (layer.outputs seeds located) i incoming).mp member
  rcases List.mem_append.mp present with present | present
  · rcases List.mem_map.mp present with ⟨old, old_member, equality⟩
    have good := ordinary old old_member
    change (fun out : (j : Fin p) × PacketArrival links threshold Label 2 (layer.previousNode j) =>
      pred out.1 out.2) ⟨i, incoming⟩
    rw [← equality]
    exact good
  · rcases List.mem_ofFn.mp present with ⟨index, equality⟩
    change (fun out : (j : Fin p) × PacketArrival links threshold Label 2 (layer.previousNode j) =>
      pred out.1 out.2) ⟨i, incoming⟩
    rw [← equality]
    exact exceptional index

theorem exceptionalArrival_usesOnly
    (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) (base : Finset Link)
    (preselected : layer.preselected ⊆ base)
    (supported : ∀ i, (seeds i).UsesOnly base) (i : Fin e) :
    (layer.exceptionalArrival seeds located i).UsesOnly base := by
  refine ⟨supported (.inr i), ?_⟩
  intro link member
  apply preselected
  apply layer.exceptional_supported i link
  have used_equal : (layer.exceptionalArrival seeds located i).arrival.used = (layer.exceptionalExit i).used :=
    SelectedLinkWalk.used_cast (located (.inr i)).symm rfl (layer.exceptionalExit i)
  rw [used_equal] at member
  exact member

theorem outbound_usesOnly
    (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) (base : Finset Link)
    (preselected : layer.preselected ⊆ base) (supported : ∀ i, (seeds i).UsesOnly base) :
    ∀ i, ∀ incoming ∈ layer.outbound seeds located i,
      incoming.UsesOnly ((layer.ordinaryResult seeds located).selected base) := by
  apply layer.outbound_all seeds located
  · intro incoming member
    have good := LayerSweep.result_usesOnly layer.plans (fun i => seeds (.inl i))
      (fun i => located (.inl i)) base (layer.plan_preselected.trans preselected) (fun i => supported (.inl i))
    exact incoming.2.castCurrent_usesOnly (layer.planTarget_eq incoming.1) _ (good.2 incoming member)
  · intro i
    exact (layer.exceptionalArrival seeds located i).usesOnly_mono
      (layer.exceptionalArrival_usesOnly seeds located base preselected supported i)
      (LayerSweep.base_subset_selected layer.plans _ _ base)

theorem outbound_freeBound
    (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) (depth : ℕ)
    (bounded : ∀ i, (seeds i).FreeBound depth) :
    ∀ i, ∀ incoming ∈ layer.outbound seeds located i, incoming.packet.FreeBound depth := by
  apply layer.outbound_all seeds located
  · intro incoming member
    have good := LayerSweep.result_freeBound layer.plans (fun i => seeds (.inl i))
      (fun i => located (.inl i)) depth (fun i => bounded (.inl i))
    simpa only [PacketArrival.castCurrent_packet] using good.2 incoming member
  · intro i
    exact bounded (.inr i)

theorem exceptionalArrival_cost
    (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i) (price : Link → ℝ) (i : Fin e) :
    (layer.exceptionalArrival seeds located i).arrival.cost price = (layer.exceptionalExit i).cost price :=
  SelectedLinkWalk.cost_cast price (located (.inr i)).symm rfl (layer.exceptionalExit i)

theorem reindex_routeBounds {current other : Vertex} (equal : current = other)
    (incoming : PacketArrival links threshold Label 2 current)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (bounded : incoming.packet.routing.CostBounds price originCost boundaryCost ∧
      incoming.arrival.cost price ≤ boundaryCost) :
    (incoming.castCurrent equal).packet.routing.CostBounds price originCost boundaryCost ∧
      (incoming.castCurrent equal).arrival.cost price ≤ boundaryCost := by
  subst other
  exact bounded

theorem outbound_routeBounds
    (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold Label)
    (located : ∀ i, (seeds i).origin = layer.node i)
    (price : Link → ℝ) (originCost boundaryCost : ℝ) (origin_nonneg : 0 ≤ originCost)
    (local_bounds : LayerRouteBounds layer.plans price originCost boundaryCost)
    (exceptional_bound : ∀ i, (layer.exceptionalExit i).cost price ≤ boundaryCost)
    (bounded : ∀ i, (seeds i).routing.CostBounds price originCost boundaryCost) :
    ∀ i, ∀ incoming ∈ layer.outbound seeds located i,
      incoming.packet.routing.CostBounds price originCost boundaryCost ∧
        incoming.arrival.cost price ≤ boundaryCost := by
  apply layer.outbound_all seeds located
  · intro incoming member
    have good := LayerSweep.result_routeBounds layer.plans (fun i => seeds (.inl i))
      (fun i => located (.inl i)) price originCost boundaryCost origin_nonneg local_bounds
      (fun i => bounded (.inl i))
    exact reindex_routeBounds (layer.planTarget_eq incoming.1) incoming.2 price originCost boundaryCost
      (good.2 incoming member)
  · intro i
    exact ⟨bounded (.inr i), (layer.exceptionalArrival_cost seeds located price i).le.trans (exceptional_bound i)⟩

end PacketLayer
end BuyAtBulkTight.Spanner
