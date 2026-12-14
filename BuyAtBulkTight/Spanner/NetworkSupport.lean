import BuyAtBulkTight.Spanner.LayerNetwork

set_option autoImplicit false

/-! # Concrete selected-link support for the entire ball computation -/

namespace BuyAtBulkTight.Spanner.LayerNetwork
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) {threshold : ℝ}

noncomputable def preselected : ℕ → ℕ → Finset Link := by
  classical
  exact fun fuel depth => match fuel with
  | 0 => ∅
  | fuel + 1 => (network.layer depth).preselected ∪ preselected fuel (depth + 1)

noncomputable def withBought (base : Finset Link) (fuel depth : ℕ) : Finset Link := by
  classical
  exact base ∪ network.bought (threshold := threshold) fuel depth

noncomputable def selected (fuel depth : ℕ) : Finset Link :=
  network.withBought (threshold := threshold) (network.preselected fuel depth) fuel depth

theorem pull_usesOnly (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (selected : Finset Link) (supported : ∀ i, ∀ packet ∈ inherited i, packet.UsesOnly selected) :
    ∀ i, ∀ packet ∈ network.pull depth inherited i, packet.UsesOnly selected := by
  intro i packet member
  rcases List.mem_map.mp member with ⟨old, present, rfl⟩
  exact old.castCurrent_usesOnly _ selected (supported _ old present)

theorem push_usesOnly (depth : ℕ)
    (outbound : (i : Fin (network.previousCount depth)) →
      List (PacketArrival links threshold Label 2 ((network.layer depth).previousNode i)))
    (selected : Finset Link) (supported : ∀ i, ∀ packet ∈ outbound i, packet.UsesOnly selected) :
    ∀ i, ∀ packet ∈ network.push depth outbound i, packet.UsesOnly selected := by
  intro i packet member
  rcases List.mem_map.mp member with ⟨old, present, rfl⟩
  exact old.castCurrent_usesOnly _ selected (supported _ old present)

theorem seeds_usesOnly (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (selected : Finset Link) (supported : ∀ i, ∀ packet ∈ inherited i, packet.UsesOnly selected) :
    ∀ i, (network.seeds depth inherited i).UsesOnly selected := by
  intro i
  exact PacketBoundary.startPacket_usesOnly _ _ _ _ _ selected
    (network.pull_usesOnly depth inherited selected supported i)

theorem route_usesOnly (depth : ℕ) (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (base : Finset Link) (exits : (network.layer depth).preselected ⊆ base)
    (supported : ∀ i, ∀ packet ∈ inherited i, packet.UsesOnly base) :
    ∀ i, ∀ packet ∈ network.route depth inherited i,
      packet.UsesOnly (((network.layer depth).ordinaryResult (network.seeds depth inherited)
        (network.seeds_located depth inherited)).selected base) := by
  apply network.push_usesOnly
  exact (network.layer depth).outbound_usesOnly _ _ base exits
    (network.seeds_usesOnly depth inherited base supported)

theorem incoming_usesOnly (fuel depth : ℕ) (base : Finset Link)
    (exits : network.preselected fuel depth ⊆ base) :
    ∀ i, ∀ packet ∈ network.incoming (threshold := threshold) fuel depth i,
      packet.UsesOnly (network.withBought (threshold := threshold) base fuel depth) := by
  classical
  induction fuel generalizing depth base with
  | zero => simp [incoming]
  | succ fuel ih =>
      have deeper_exits : network.preselected fuel (depth + 1) ⊆ base :=
        Finset.subset_union_right.trans exits
      have current_exits : (network.layer depth).preselected ⊆ base :=
        Finset.subset_union_left.trans exits
      let larger := network.withBought (threshold := threshold) base fuel (depth + 1)
      have inherited := ih (depth + 1) base deeper_exits
      have routed := network.route_usesOnly depth (network.incoming fuel (depth + 1)) larger
        (current_exits.trans Finset.subset_union_left) inherited
      intro i packet member
      have supported := routed i packet member
      have sets : ((network.layer depth).ordinaryResult
          (network.seeds depth (network.incoming (threshold := threshold) fuel (depth + 1)))
          (network.seeds_located depth (network.incoming fuel (depth + 1)))).selected larger =
          network.withBought (threshold := threshold) base (fuel + 1) depth := by
        simp only [SweepState.selected, bought, stageResult, withBought, larger, Finset.union_assoc]
      simpa only [sets] using supported

theorem finish_usesOnly (fuel : ℕ) (root : network.Level 0) :
    (network.finish (threshold := threshold) fuel root).UsesOnly (network.selected (threshold := threshold) fuel 0) :=
  PacketBoundary.startPacket_usesOnly _ _ _ _ _ _
    (network.incoming_usesOnly fuel 0 (network.preselected fuel 0) (Finset.Subset.refl _) root)

end BuyAtBulkTight.Spanner.LayerNetwork
