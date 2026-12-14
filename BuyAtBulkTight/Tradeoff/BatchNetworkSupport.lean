import BuyAtBulkTight.Tradeoff.BatchNetwork
import BuyAtBulkTight.Spanner.NetworkMembership

set_option autoImplicit false

namespace BuyAtBulkTight.Tradeoff.BatchNetwork
open Spanner
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) (g : ℝ) (hg : 1 < g)

noncomputable def withBought (base : Finset Link) (fuel depth : ℕ) : Finset Link := by
  classical
  exact base ∪ bought network g hg fuel depth

noncomputable def selected (fuel depth : ℕ) : Finset Link :=
  withBought network g hg (network.preselected fuel depth) fuel depth

theorem route_usesOnly (depth : ℕ) (inherited : network.Arrivals (threshold := g) (depth+1))
    (base : Finset Link) (exits : (network.layer depth).preselected ⊆ base)
    (supported : ∀ i, ∀ packet ∈ inherited i, packet.UsesOnly base) :
    ∀ i, ∀ packet ∈ route network g hg depth inherited i,
      packet.UsesOnly ((BatchPacketLayer.ordinaryResult (network.layer depth) g hg
        (network.seeds depth inherited) (network.seeds_located depth inherited)).selected base) := by
  apply network.push_usesOnly
  exact BatchPacketLayer.outbound_usesOnly (network.layer depth) g hg _ _ base exits
    (network.seeds_usesOnly depth inherited base supported)

theorem incoming_usesOnly (fuel depth : ℕ) (base : Finset Link)
    (exits : network.preselected fuel depth ⊆ base) :
    ∀ i, ∀ packet ∈ incoming network g hg fuel depth i,
      packet.UsesOnly (withBought network g hg base fuel depth) := by
  classical
  induction fuel generalizing depth base with
  | zero => simp [incoming]
  | succ fuel ih =>
    have deeper_exits : network.preselected fuel (depth+1) ⊆ base :=
      Finset.subset_union_right.trans exits
    have current_exits : (network.layer depth).preselected ⊆ base :=
      Finset.subset_union_left.trans exits
    let larger := withBought network g hg base fuel (depth+1)
    have inherited := ih (depth+1) base deeper_exits
    have routed := route_usesOnly network g hg depth (incoming network g hg fuel (depth+1)) larger
      (current_exits.trans Finset.subset_union_left) inherited
    intro i packet member
    have supported := routed i packet member
    have sets : (BatchPacketLayer.ordinaryResult (network.layer depth) g hg
        (network.seeds depth (incoming network g hg fuel (depth+1)))
        (network.seeds_located depth (incoming network g hg fuel (depth+1)))).selected larger =
        withBought network g hg base (fuel+1) depth := by
      simp only [SweepState.selected, bought, stageResult, withBought, larger, Finset.union_assoc]
    simpa only [sets] using supported

theorem finish_usesOnly (fuel : ℕ) (root : network.Level 0) :
    (finish network g hg fuel root).UsesOnly (selected network g hg fuel 0) :=
  PacketBoundary.startPacket_usesOnly _ _ _ _ _ _
    (incoming_usesOnly network g hg fuel 0 (network.preselected fuel 0) (Finset.Subset.refl _) root)

theorem bought_property (pred : Link → Prop)
    (shortcut : ∀ depth plan origin current before,
      pred ((network.layer depth).plans.shortcut plan origin current before)) (fuel depth : ℕ) :
    ∀ link ∈ bought network g hg fuel depth, pred link := by
  classical
  induction fuel generalizing depth with
  | zero => simp [bought]
  | succ fuel ih =>
    intro link member
    rcases Finset.mem_union.mp member with earlier | current
    · exact ih (depth+1) link earlier
    · obtain ⟨purchase,present,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp current)
      exact (survivorRule (network.layer depth).plans g hg).run_purchase_property pred
        (fun _ packet => shortcut depth packet.plan packet.origin packet.current packet.before)
        _ (by simp [LayerSweep.initial]) _ purchase present

theorem selected_property (pred : Link → Prop)
    (shortcut : ∀ depth plan origin current before,
      pred ((network.layer depth).plans.shortcut plan origin current before))
    (exits : ∀ depth link, link ∈ (network.layer depth).preselected → pred link) (fuel depth : ℕ) :
    ∀ link ∈ selected network g hg fuel depth, pred link := by
  classical
  intro link member
  rcases Finset.mem_union.mp member with exit | bought
  · exact network.preselected_property pred exits fuel depth link exit
  · exact bought_property network g hg pred shortcut fuel depth link bought

end BuyAtBulkTight.Tradeoff.BatchNetwork
