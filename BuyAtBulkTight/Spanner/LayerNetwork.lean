import BuyAtBulkTight.Spanner.PacketLayer

set_option autoImplicit false

/-!
# The complete bottom-up packet computation in a layered ball

The network supplies actual plans and actual exits for every layer, together
with the indexing bijections. `incoming fuel depth` executes the deeper
layers first, merges their entire inherited histories with each newly seen
cluster's initial packet, and routes the resulting packets one layer closer
to the root. Initial mass is assigned once, when a cluster is first inserted.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v w z

structure LayerNetwork {Vertex : Type u} {Link : Type v}
    (links : LinkSystem Vertex Link) (Label : Type w) where
  Level : ℕ → Type u
  finite : ∀ depth, Fintype (Level depth)
  node : ∀ depth, Level depth → Vertex
  ordinaryCount : ℕ → ℕ
  exceptionalCount : ℕ → ℕ
  previousCount : ℕ → ℕ
  layer : ∀ depth, PacketLayer links (ordinaryCount depth) (exceptionalCount depth) (previousCount depth)
  source : ∀ depth, (Fin (ordinaryCount depth) ⊕ Fin (exceptionalCount depth)) ≃ Level (depth + 1)
  previous : ∀ depth, Fin (previousCount depth) ≃ Level depth
  source_node : ∀ depth i, (layer depth).node i = node (depth + 1) (source depth i)
  previous_node : ∀ depth i, (layer depth).previousNode i = node depth (previous depth i)
  label : ∀ depth, Level depth → Label
  mass : ∀ depth, Level depth → ℝ
  positive : ∀ depth i, 0 < mass depth i

namespace LayerNetwork
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) {threshold : ℝ}

instance (depth : ℕ) : Fintype (network.Level depth) := network.finite depth

abbrev Arrivals (depth : ℕ) :=
  (i : network.Level depth) → List (PacketArrival links threshold Label 2 (network.node depth i))

noncomputable def pull (depth : ℕ) (incoming : network.Arrivals (threshold := threshold) (depth + 1))
    (i : Fin (network.ordinaryCount depth) ⊕ Fin (network.exceptionalCount depth)) :
    List (PacketArrival links threshold Label 2 ((network.layer depth).node i)) :=
  (incoming (network.source depth i)).map (fun packet => packet.castCurrent (network.source_node depth i).symm)

noncomputable def seeds (depth : ℕ) (incoming : network.Arrivals (threshold := threshold) (depth + 1))
    (i : Fin (network.ordinaryCount depth) ⊕ Fin (network.exceptionalCount depth)) :
    RoutedPacket links threshold Label :=
  PacketBoundary.startPacket ((network.layer depth).node i)
    (network.label (depth + 1) (network.source depth i))
    (network.mass (depth + 1) (network.source depth i))
    (network.positive (depth + 1) (network.source depth i)) (network.pull depth incoming i)

theorem seeds_located (depth : ℕ) (incoming : network.Arrivals (threshold := threshold) (depth + 1))
    (i : Fin (network.ordinaryCount depth) ⊕ Fin (network.exceptionalCount depth)) :
    (network.seeds depth incoming i).origin = (network.layer depth).node i :=
  PacketBoundary.startPacket_origin _ _ _ _ _

noncomputable def push (depth : ℕ)
    (outbound : (i : Fin (network.previousCount depth)) →
      List (PacketArrival links threshold Label 2 ((network.layer depth).previousNode i))) :
    network.Arrivals (threshold := threshold) depth :=
  fun i => (outbound ((network.previous depth).symm i)).map fun packet =>
    packet.castCurrent (by simpa using network.previous_node depth ((network.previous depth).symm i))

noncomputable def route (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1)) :
    network.Arrivals (threshold := threshold) depth :=
  network.push depth ((network.layer depth).outbound (network.seeds depth inherited)
    (network.seeds_located depth inherited))

noncomputable def incoming : (fuel depth : ℕ) → network.Arrivals (threshold := threshold) depth
  | 0, _ => fun _ => []
  | fuel + 1, depth =>
      let inherited := incoming fuel (depth + 1)
      network.route depth inherited

noncomputable def stageResult (fuel depth : ℕ) :
    SweepState links (network.layer depth).plans threshold Label :=
  (network.layer depth).ordinaryResult (network.seeds depth (network.incoming fuel (depth + 1)))
    (network.seeds_located depth (network.incoming fuel (depth + 1)))

noncomputable def bought : ℕ → ℕ → Finset Link := by
  classical
  exact fun fuel depth => match fuel with
  | 0 => ∅
  | fuel + 1 => bought fuel (depth + 1) ∪
      ((network.stageResult (threshold := threshold) fuel depth).purchases.map Prod.snd).toFinset

noncomputable def spent : ℕ → ℕ → ℝ
  | 0, _ => 0
  | fuel + 1, depth => spent fuel (depth + 1) +
      (network.stageResult (threshold := threshold) fuel depth).spent

noncomputable def finish (fuel : ℕ) (root : network.Level 0) : RoutedPacket links threshold Label :=
  PacketBoundary.startPacket (network.node 0 root) (network.label 0 root)
    (network.mass 0 root) (network.positive 0 root) (network.incoming fuel 0 root)

@[simp] theorem finish_origin (fuel : ℕ) (root : network.Level 0) :
    (network.finish (threshold := threshold) fuel root).origin = network.node 0 root :=
  PacketBoundary.startPacket_origin _ _ _ _ _

theorem pull_packets (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (pred : RoutedPacket links threshold Label → Prop)
    (good : ∀ i, ∀ packet ∈ inherited i, pred packet.packet) :
    ∀ i, ∀ packet ∈ network.pull depth inherited i, pred packet.packet := by
  intro i packet member
  rcases List.mem_map.mp member with ⟨old, present, rfl⟩
  simpa only [PacketArrival.castCurrent_packet] using good _ old present

theorem push_packets (depth : ℕ)
    (outbound : (i : Fin (network.previousCount depth)) →
      List (PacketArrival links threshold Label 2 ((network.layer depth).previousNode i)))
    (pred : RoutedPacket links threshold Label → Prop)
    (good : ∀ i, ∀ packet ∈ outbound i, pred packet.packet) :
    ∀ i, ∀ packet ∈ network.push depth outbound i, pred packet.packet := by
  intro i packet member
  rcases List.mem_map.mp member with ⟨old, present, rfl⟩
  simpa only [PacketArrival.castCurrent_packet] using good _ old present

theorem route_freeBound (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (bound : ℕ) (bounded : ∀ i, ∀ packet ∈ inherited i, packet.packet.FreeBound bound) :
    ∀ i, ∀ packet ∈ network.route depth inherited i, packet.packet.FreeBound (bound + 1) := by
  apply network.push_packets depth _ (fun packet => packet.FreeBound (bound + 1))
  apply (network.layer depth).outbound_freeBound _ _ (bound + 1)
  intro i
  apply PacketBoundary.startPacket_freeBound _ _ _ _ _ bound
  exact network.pull_packets depth inherited (fun packet => packet.FreeBound bound) bounded i

theorem route_empty_freeBound (depth : ℕ) :
    ∀ i, ∀ packet ∈ network.route (threshold := threshold) depth (fun _ => []) i, packet.packet.FreeBound 0 := by
  apply network.push_packets depth _ (fun packet => packet.FreeBound 0)
  apply (network.layer depth).outbound_freeBound _ _ 0
  intro i
  change (PacketBoundary.startPacket _ _ _ _ (network.pull depth (fun _ => []) i)).FreeBound 0
  simp only [pull, List.map_nil, PacketBoundary.startPacket]
  exact RoutedPacket.singleton_freeBound _ _ _ _ 0

theorem incoming_freeBound (fuel depth : ℕ) :
    ∀ i, ∀ packet ∈ network.incoming (threshold := threshold) (fuel + 1) depth i,
      packet.packet.FreeBound fuel := by
  induction fuel generalizing depth with
  | zero => exact network.route_empty_freeBound depth
  | succ fuel ih => exact network.route_freeBound depth _ fuel (ih (depth + 1))

theorem finish_freeBound (fuel : ℕ) (root : network.Level 0) :
    (network.finish (threshold := threshold) fuel root).FreeBound fuel := by
  cases fuel with
  | zero => exact RoutedPacket.singleton_freeBound _ _ _ _ 0
  | succ fuel =>
      exact PacketBoundary.startPacket_freeBound _ _ _ _ _ fuel (network.incoming_freeBound fuel 0 root)

noncomputable def measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M) (depth : ℕ)
    (arrivals : network.Arrivals (threshold := threshold) depth) : M :=
  ∑ i, ((arrivals i).map (fun packet => value packet.packet)).sum

theorem pull_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M) (depth : ℕ)
    (inherited : network.Arrivals (threshold := threshold) (depth + 1)) :
    (∑ i, ((network.pull depth inherited i).map (fun packet => value packet.packet)).sum) =
      network.measure value (depth + 1) inherited := by
  simp only [pull, List.map_map, Function.comp_def, PacketArrival.castCurrent_packet]
  exact (network.source depth).sum_comp
    (fun i => ((inherited i).map (fun packet => value packet.packet)).sum)

theorem push_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M) (depth : ℕ)
    (outbound : (i : Fin (network.previousCount depth)) →
      List (PacketArrival links threshold Label 2 ((network.layer depth).previousNode i))) :
    network.measure value depth (network.push depth outbound) =
      ∑ i, ((outbound i).map (fun packet => value packet.packet)).sum := by
  simp only [measure, push, List.map_map, Function.comp_def, PacketArrival.castCurrent_packet]
  exact (network.previous depth).symm.sum_comp
    (fun i => ((outbound i).map (fun packet => value packet.packet)).sum)

noncomputable def levelTokens (depth : ℕ) : Multiset (Label × Vertex × ℝ) :=
  ∑ i : network.Level depth, {(network.label depth i, network.node depth i, network.mass depth i)}

noncomputable def deeperTokens : ℕ → ℕ → Multiset (Label × Vertex × ℝ)
  | 0, _ => 0
  | fuel + 1, depth => network.levelTokens (depth + 1) + deeperTokens fuel (depth + 1)

theorem seeds_tokens (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1)) :
    (∑ i, (network.seeds depth inherited i).tokens) =
      network.levelTokens (depth + 1) + network.measure RoutedPacket.tokens (depth + 1) inherited := by
  simp only [seeds, PacketBoundary.startPacket_tokens, Finset.sum_add_distrib, network.source_node]
  rw [network.pull_measure RoutedPacket.tokens depth inherited]
  congr 1
  exact (network.source depth).sum_comp (fun i =>
    ({(network.label (depth + 1) i, network.node (depth + 1) i, network.mass (depth + 1) i)} :
      Multiset (Label × Vertex × ℝ)))

theorem route_tokens (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1)) :
    network.measure RoutedPacket.tokens depth (network.route depth inherited) =
      network.levelTokens (depth + 1) + network.measure RoutedPacket.tokens (depth + 1) inherited := by
  rw [route, network.push_measure]
  rw [(network.layer depth).outbound_measure RoutedPacket.tokens
    (fun incoming => PlannedArrival.merge_tokens incoming)]
  exact network.seeds_tokens depth inherited

theorem incoming_tokens (fuel depth : ℕ) :
    network.measure RoutedPacket.tokens depth (network.incoming (threshold := threshold) fuel depth) =
      network.deeperTokens fuel depth := by
  induction fuel generalizing depth with
  | zero => simp [incoming, measure, deeperTokens]
  | succ fuel ih =>
      change network.measure RoutedPacket.tokens depth
        (network.route depth (network.incoming fuel (depth + 1))) = _
      rw [network.route_tokens, ih]
      rfl

theorem finish_tokens (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) :
    (network.finish (threshold := threshold) fuel root).tokens =
      {(network.label 0 root, network.node 0 root, network.mass 0 root)} + network.deeperTokens fuel 0 := by
  classical
  rw [finish, PacketBoundary.startPacket_tokens]
  congr 1
  have single : network.measure RoutedPacket.tokens 0 (network.incoming (threshold := threshold) fuel 0) =
      ((network.incoming (threshold := threshold) fuel 0 root).map (fun packet => packet.packet.tokens)).sum := by
    apply Finset.sum_eq_single root
    · intro i _ different
      exact False.elim (different (unique i))
    · simp
  exact single.symm.trans (network.incoming_tokens fuel 0)

end LayerNetwork
end BuyAtBulkTight.Spanner
