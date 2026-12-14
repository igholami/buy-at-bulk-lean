import BuyAtBulkTight.Tradeoff.BatchNetworkRouting
import BuyAtBulkTight.Spanner.BallPackets

set_option autoImplicit false

/-!
# Actual ball vertices in the multi-survivor packet

Each ball vertex contributes a unit-mass token. The bottom-up sweep
preserves exactly this multiset, giving a bijection to the final packet's
leaves and a concrete supported route from every ball vertex to its root.
-/

noncomputable section
namespace BuyAtBulkTight.Tradeoff
open Spanner
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace BatchNetwork
variable {V E L : Type} {links : LinkSystem V E} (network : LayerNetwork links L)

theorem finish_tokens_eq_sum (g : ℝ) (hg : 1 < g) (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) :
    (finish network g hg fuel root).tokens = ∑ i : Fin (fuel + 1), network.levelTokens i.val := by
  have hzero : network.levelTokens 0 = {(network.label 0 root, network.node 0 root, network.mass 0 root)} := by
    apply Finset.sum_eq_single root
    · intro i _ hne
      exact False.elim (hne (unique i))
    · simp
  rw [finish_tokens network g hg fuel root unique, network.deeperTokens_eq_sum, Fin.sum_univ_succ]
  simp [hzero]

end BatchNetwork

namespace BatchBall
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
    (S : F.CoverState cluster) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (root : K) (radius : ℕ) (g : ℝ) (hg : 1 < g)

abbrev network :=
  F.geometricNetwork cluster S.trees price hp root (fun _ => 1) (fun _ => by norm_num)

def packet : RoutedPacket (F.clusterLinkSystem cluster) g K :=
  BatchNetwork.finish (network S price hp root) g hg radius (F.rootLevel cluster S.trees root)

theorem packet_tokens : (packet S price hp root radius g hg).tokens =
    ∑ c ∈ S.ball root radius, ({(c, c, (1 : ℝ))} : Multiset (K × K × ℝ)) := by
  have h := BatchNetwork.finish_tokens_eq_sum (network S price hp root) g hg radius
    (F.rootLevel cluster S.trees root) (F.rootLevel_unique cluster S.trees root)
  change (packet S price hp root radius g hg).tokens =
    ∑ d : Fin (radius + 1), ∑ c : F.LayerVertex S.trees cluster root d.val,
      ({(c.val, c.val, (1 : ℝ))} : Multiset (K × K × ℝ)) at h
  exact h.trans (S.sum_layers_eq_ball root radius (fun c => {(c, c, (1 : ℝ))}))

theorem packet_card : Fintype.card (packet S price hp root radius g hg).tree.Leaf =
    (S.ball root radius).card := by
  rw [← RoutedPacket.tokens_card, packet_tokens]
  change tokenCardHom (K × K × ℝ) (∑ c ∈ S.ball root radius, {(c, c, (1 : ℝ))}) = _
  rw [map_sum]
  change (∑ c ∈ S.ball root radius, Multiset.card {(c, c, (1 : ℝ))}) = _
  simp

theorem packet_mass : (packet S price hp root radius g hg).tree.mass = (S.ball root radius).card := by
  rw [← RoutedPacket.tokens_mass, packet_tokens, map_sum]
  change (∑ c ∈ S.ball root radius,
    (Multiset.map (fun token : K × K × ℝ => token.2.2) {(c, c, (1 : ℝ))}).sum) = _
  simp

def leaf (c : {c : K // c ∈ S.ball root radius}) :
    (packet S price hp root radius g hg).tree.Leaf :=
  BatchNetwork.leafFor (network S price hp root) g hg radius (F.rootLevel cluster S.trees root)
    (F.rootLevel_unique cluster S.trees root) (S.projection.dist root c.val)
    ((S.mem_ball_iff root radius c.val).mp c.property).2
    ⟨c.val, ((S.mem_ball_iff root radius c.val).mp c.property).1, rfl⟩

theorem leaf_source (c : {c : K // c ∈ S.ball root radius}) :
    (packet S price hp root radius g hg).routing.source (leaf S price hp root radius g hg c) = c.val :=
  BatchNetwork.leafFor_source (network S price hp root) g hg radius (F.rootLevel cluster S.trees root)
    (F.rootLevel_unique cluster S.trees root) (S.projection.dist root c.val)
    ((S.mem_ball_iff root radius c.val).mp c.property).2
    ⟨c.val, ((S.mem_ball_iff root radius c.val).mp c.property).1, rfl⟩

theorem leaf_mass (c : {c : K // c ∈ S.ball root radius}) :
    (packet S price hp root radius g hg).tree.initialMass (leaf S price hp root radius g hg c) = 1 :=
  BatchNetwork.leafFor_mass (network S price hp root) g hg radius (F.rootLevel cluster S.trees root)
    (F.rootLevel_unique cluster S.trees root) (S.projection.dist root c.val)
    ((S.mem_ball_iff root radius c.val).mp c.property).2
    ⟨c.val, ((S.mem_ball_iff root radius c.val).mp c.property).1, rfl⟩

theorem leaf_injective : Function.Injective (leaf S price hp root radius g hg) := by
  intro c e he
  apply Subtype.ext
  calc
    c.val = _ := (leaf_source S price hp root radius g hg c).symm
    _ = _ := congrArg (packet S price hp root radius g hg).routing.source he
    _ = e.val := leaf_source S price hp root radius g hg e

def leafEquiv : {c : K // c ∈ S.ball root radius} ≃ (packet S price hp root radius g hg).tree.Leaf :=
  Equiv.ofBijective (leaf S price hp root radius g hg)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨leaf_injective S price hp root radius g hg, by rw [packet_card]; simp⟩)

theorem packet_unitMass (l : (packet S price hp root radius g hg).tree.Leaf) :
    (packet S price hp root radius g hg).tree.initialMass l = 1 := by
  obtain ⟨c, rfl⟩ := (leafEquiv S price hp root radius g hg).surjective l
  exact leaf_mass S price hp root radius g hg c

def route (c : {c : K // c ∈ S.ball root radius}) :
    SelectedLinkWalk (F.clusterLinkSystem cluster) c.val root :=
  ((packet S price hp root radius g hg).routing.toWalk (leaf S price hp root radius g hg c)).cast
    (leaf_source S price hp root radius g hg c)
    (BatchNetwork.finish_origin (network S price hp root) g hg radius (F.rootLevel cluster S.trees root))

def selected : Finset F.Link := BatchNetwork.selected (network S price hp root) g hg radius 0

@[simp] theorem route_cost_eq (effective : F.Link → ℝ) (c : {c : K // c ∈ S.ball root radius}) :
    (route S price hp root radius g hg c).cost effective =
      ((packet S price hp root radius g hg).routing.toWalk
        (leaf S price hp root radius g hg c)).cost effective := by
  unfold route
  erw [SelectedLinkWalk.cost_cast]
  rfl

theorem route_supported (c : {c : K // c ∈ S.ball root radius}) :
    (route S price hp root radius g hg c).UsesOnly (selected S price hp root radius g hg) :=
  BatchNetwork.routeFor_usesOnly (network S price hp root) g hg radius (F.rootLevel cluster S.trees root)
    (F.rootLevel_unique cluster S.trees root) (S.projection.dist root c.val)
    ((S.mem_ball_iff root radius c.val).mp c.property).2
    ⟨c.val, ((S.mem_ball_iff root radius c.val).mp c.property).1, rfl⟩

theorem packet_freeBound : (packet S price hp root radius g hg).FreeBound radius :=
  BatchNetwork.finish_freeBound (network S price hp root) g hg radius (F.rootLevel cluster S.trees root)

#print axioms packet_tokens
#print axioms leafEquiv
#print axioms route_supported

end BatchBall
end BuyAtBulkTight.Tradeoff
