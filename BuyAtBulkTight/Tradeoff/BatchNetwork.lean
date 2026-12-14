import BuyAtBulkTight.Tradeoff.BatchPacketLayer
import BuyAtBulkTight.Spanner.NetworkCost
import BuyAtBulkTight.Spanner.NetworkBuying

set_option autoImplicit false

/-! Bottom-up execution of every actual multi-survivor layer in a ball. -/
namespace BuyAtBulkTight.Tradeoff.BatchNetwork
open Spanner
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) (g : ℝ) (hg : 1 < g)

noncomputable def route (depth : ℕ) (inherited : network.Arrivals (threshold := g) (depth+1)) :
    network.Arrivals (threshold := g) depth :=
  network.push depth (BatchPacketLayer.outbound (network.layer depth) g hg
    (network.seeds depth inherited) (network.seeds_located depth inherited))

noncomputable def incoming : (fuel depth : ℕ) → network.Arrivals (threshold := g) depth
  | 0, _ => fun _ => []
  | fuel+1, depth => route network g hg depth (incoming fuel (depth+1))

noncomputable def stageResult (fuel depth : ℕ) : SweepState links (network.layer depth).plans g Label :=
  BatchPacketLayer.ordinaryResult (network.layer depth) g hg
    (network.seeds depth (incoming network g hg fuel (depth+1)))
    (network.seeds_located depth (incoming network g hg fuel (depth+1)))

noncomputable def bought : ℕ → ℕ → Finset Link := by
  classical
  exact fun fuel depth => match fuel with
  | 0 => ∅
  | fuel+1 => bought fuel (depth+1) ∪
      ((stageResult network g hg fuel depth).purchases.map Prod.snd).toFinset

noncomputable def spent : ℕ → ℕ → ℝ
  | 0, _ => 0
  | fuel+1, depth => spent fuel (depth+1) + (stageResult network g hg fuel depth).spent

noncomputable def finish (fuel : ℕ) (root : network.Level 0) : RoutedPacket links g Label :=
  PacketBoundary.startPacket (network.node 0 root) (network.label 0 root)
    (network.mass 0 root) (network.positive 0 root) (incoming network g hg fuel 0 root)

@[simp] theorem finish_origin (fuel : ℕ) (root : network.Level 0) :
    (finish network g hg fuel root).origin = network.node 0 root :=
  PacketBoundary.startPacket_origin _ _ _ _ _

theorem route_tokens (depth : ℕ) (inherited : network.Arrivals (threshold := g) (depth+1)) :
    network.measure RoutedPacket.tokens depth (route network g hg depth inherited) =
      network.levelTokens (depth+1) + network.measure RoutedPacket.tokens (depth+1) inherited := by
  rw [route, network.push_measure, BatchPacketLayer.outbound_tokens]
  exact network.seeds_tokens depth inherited

theorem incoming_tokens (fuel depth : ℕ) :
    network.measure RoutedPacket.tokens depth (incoming network g hg fuel depth) =
      network.deeperTokens fuel depth := by
  induction fuel generalizing depth with
  | zero => simp [incoming, LayerNetwork.measure, LayerNetwork.deeperTokens]
  | succ fuel ih =>
    change network.measure RoutedPacket.tokens depth
      (route network g hg depth (incoming network g hg fuel (depth+1))) = _
    rw [route_tokens, ih]
    rfl

theorem finish_tokens (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) :
    (finish network g hg fuel root).tokens =
      {(network.label 0 root,network.node 0 root,network.mass 0 root)} + network.deeperTokens fuel 0 := by
  classical
  rw [finish, PacketBoundary.startPacket_tokens]
  congr 1
  have single : network.measure RoutedPacket.tokens 0 (incoming network g hg fuel 0) =
      ((incoming network g hg fuel 0 root).map (fun packet => packet.packet.tokens)).sum := by
    apply Finset.sum_eq_single root
    · intro i _ different
      exact False.elim (different (unique i))
    · simp
  exact single.symm.trans (incoming_tokens network g hg fuel 0)

theorem route_freeBound (depth : ℕ) (inherited : network.Arrivals (threshold := g) (depth+1))
    (bound : ℕ) (bounded : ∀ i, ∀ packet ∈ inherited i, packet.packet.FreeBound bound) :
    ∀ i, ∀ packet ∈ route network g hg depth inherited i, packet.packet.FreeBound (bound+1) := by
  apply network.push_packets depth _ (fun packet => packet.FreeBound (bound+1))
  apply BatchPacketLayer.outbound_freeBound (network.layer depth) g hg _ _ (bound+1)
  intro i
  apply PacketBoundary.startPacket_freeBound _ _ _ _ _ bound
  exact network.pull_packets depth inherited (fun packet => packet.FreeBound bound) bounded i

theorem route_empty_freeBound (depth : ℕ) :
    ∀ i, ∀ packet ∈ route network g hg depth (fun _ => []) i, packet.packet.FreeBound 0 := by
  apply network.push_packets depth _ (fun packet => packet.FreeBound 0)
  apply BatchPacketLayer.outbound_freeBound (network.layer depth) g hg _ _ 0
  intro i
  change (PacketBoundary.startPacket _ _ _ _ (network.pull depth (fun _ => []) i)).FreeBound 0
  simp only [LayerNetwork.pull, List.map_nil, PacketBoundary.startPacket]
  exact RoutedPacket.singleton_freeBound _ _ _ _ 0

theorem incoming_freeBound (fuel depth : ℕ) :
    ∀ i, ∀ packet ∈ incoming network g hg (fuel+1) depth i, packet.packet.FreeBound fuel := by
  induction fuel generalizing depth with
  | zero => exact route_empty_freeBound network g hg depth
  | succ fuel ih => exact route_freeBound network g hg depth _ fuel (ih (depth+1))

theorem finish_freeBound (fuel : ℕ) (root : network.Level 0) :
    (finish network g hg fuel root).FreeBound fuel := by
  cases fuel with
  | zero => exact RoutedPacket.singleton_freeBound _ _ _ _ 0
  | succ fuel =>
    exact PacketBoundary.startPacket_freeBound _ _ _ _ _ fuel (incoming_freeBound network g hg fuel 0 root)

end BuyAtBulkTight.Tradeoff.BatchNetwork
