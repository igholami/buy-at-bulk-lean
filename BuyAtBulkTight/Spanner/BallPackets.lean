import BuyAtBulkTight.Spanner.BucketRouting
import BuyAtBulkTight.Spanner.NetworkRouting
import BuyAtBulkTight.Spanner.NetworkCost

set_option autoImplicit false

/-! Every actual BFS-ball vertex contributes one initial packet. Exact
token conservation gives a bijection between ball vertices and final leaves. -/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators goldenRatio
noncomputable section
attribute [local instance] Classical.propDecidable

namespace LayerNetwork
variable {V E L : Type} {links : LinkSystem V E} (N : LayerNetwork links L)

theorem deeperTokens_eq_sum (fuel depth : ℕ) :
    N.deeperTokens fuel depth = ∑ i : Fin fuel, N.levelTokens (depth+i.val+1) := by
  induction fuel generalizing depth with
  | zero => simp [deeperTokens]
  | succ fuel ih =>
    rw [deeperTokens, ih, Fin.sum_univ_succ]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem finish_tokens_eq_sum (threshold : ℝ) (fuel : ℕ) (root : N.Level 0)
    (unique : ∀ i : N.Level 0, i = root) :
    (N.finish (threshold := threshold) fuel root).tokens =
      ∑ i : Fin (fuel+1), N.levelTokens i.val := by
  have hzero : N.levelTokens 0 = {(N.label 0 root,N.node 0 root,N.mass 0 root)} := by
    apply Finset.sum_eq_single root
    · intro i hi hne
      exact False.elim (hne (unique i))
    · simp
  rw [N.finish_tokens fuel root unique, N.deeperTokens_eq_sum, Fin.sum_univ_succ]
  simp [hzero]

end LayerNetwork

namespace TreeFamily.CoverState
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
  (S : F.CoverState cluster) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (root : K) (radius : ℕ) (mass : K → ℝ) (hm : ∀ c, 0 < mass c) (threshold : ℝ)

abbrev network := F.geometricNetwork cluster S.trees price hp root mass hm

def packet : RoutedPacket (F.clusterLinkSystem cluster) threshold K :=
  (S.network price hp root mass hm).finish radius (F.rootLevel cluster S.trees root)

theorem packet_tokens : (S.packet price hp root radius mass hm threshold).tokens =
    ∑ c ∈ S.ball root radius, ({(c,c,mass c)} : Multiset (K × K × ℝ)) := by
  have h := (S.network price hp root mass hm).finish_tokens_eq_sum threshold radius
    (F.rootLevel cluster S.trees root) (F.rootLevel_unique cluster S.trees root)
  change (S.packet price hp root radius mass hm threshold).tokens =
    ∑ d : Fin (radius+1), ∑ c : F.LayerVertex S.trees cluster root d.val,
      ({(c.val,c.val,mass c.val)} : Multiset (K × K × ℝ)) at h
  exact h.trans (S.sum_layers_eq_ball root radius (fun c => {(c,c,mass c)}))

theorem packet_card : Fintype.card (S.packet price hp root radius mass hm threshold).tree.Leaf =
    (S.ball root radius).card := by
  rw [← RoutedPacket.tokens_card, S.packet_tokens]
  change tokenCardHom (K × K × ℝ) (∑ c ∈ S.ball root radius, {(c,c,mass c)}) = _
  rw [map_sum]
  change (∑ c ∈ S.ball root radius, Multiset.card {(c,c,mass c)}) = _
  simp

theorem packet_mass : (S.packet price hp root radius mass hm threshold).tree.mass =
    ∑ c ∈ S.ball root radius, mass c := by
  rw [← RoutedPacket.tokens_mass, S.packet_tokens, map_sum]
  change (∑ c ∈ S.ball root radius,
    (Multiset.map (fun t : K × K × ℝ => t.2.2) {(c,c,mass c)}).sum) = _
  simp

def leaf (c : {c : K // c ∈ S.ball root radius}) :
    (S.packet price hp root radius mass hm threshold).tree.Leaf :=
  (S.network price hp root mass hm).leafFor radius (F.rootLevel cluster S.trees root)
    (F.rootLevel_unique cluster S.trees root) (S.projection.dist root c.val)
    ((S.mem_ball_iff root radius c.val).mp c.property).2
    ⟨c.val,((S.mem_ball_iff root radius c.val).mp c.property).1,rfl⟩

theorem leaf_source (c : {c : K // c ∈ S.ball root radius}) :
    (S.packet price hp root radius mass hm threshold).routing.source
      (S.leaf price hp root radius mass hm threshold c) = c.val :=
  (S.network price hp root mass hm).leafFor_source radius (F.rootLevel cluster S.trees root)
    (F.rootLevel_unique cluster S.trees root) (S.projection.dist root c.val)
    ((S.mem_ball_iff root radius c.val).mp c.property).2
    ⟨c.val,((S.mem_ball_iff root radius c.val).mp c.property).1,rfl⟩

theorem leaf_mass (c : {c : K // c ∈ S.ball root radius}) :
    (S.packet price hp root radius mass hm threshold).tree.initialMass
      (S.leaf price hp root radius mass hm threshold c) = mass c.val :=
  (S.network price hp root mass hm).leafFor_mass radius (F.rootLevel cluster S.trees root)
    (F.rootLevel_unique cluster S.trees root) (S.projection.dist root c.val)
    ((S.mem_ball_iff root radius c.val).mp c.property).2
    ⟨c.val,((S.mem_ball_iff root radius c.val).mp c.property).1,rfl⟩

theorem leaf_injective : Function.Injective (S.leaf price hp root radius mass hm threshold) := by
  intro c e he
  apply Subtype.ext
  calc
    c.val = _ := (S.leaf_source price hp root radius mass hm threshold c).symm
    _ = _ := congrArg (S.packet price hp root radius mass hm threshold).routing.source he
    _ = e.val := S.leaf_source price hp root radius mass hm threshold e

def leafEquiv : {c : K // c ∈ S.ball root radius} ≃
    (S.packet price hp root radius mass hm threshold).tree.Leaf :=
  Equiv.ofBijective (S.leaf price hp root radius mass hm threshold)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨S.leaf_injective price hp root radius mass hm threshold,
        by rw [S.packet_card]; simp⟩)

def route (c : {c : K // c ∈ S.ball root radius}) :
    SelectedLinkWalk (F.clusterLinkSystem cluster) c.val root :=
  ((S.packet price hp root radius mass hm threshold).routing.toWalk
    (S.leaf price hp root radius mass hm threshold c)).cast
      (S.leaf_source price hp root radius mass hm threshold c)
      ((S.network price hp root mass hm).finish_origin radius (F.rootLevel cluster S.trees root))

def selected : Finset F.Link :=
  (S.network price hp root mass hm).selected (threshold := threshold) radius 0

@[simp] theorem route_cost_eq (effective : F.Link → ℝ)
    (c : {c : K // c ∈ S.ball root radius}) :
    (S.route price hp root radius mass hm threshold c).cost effective =
      ((S.packet price hp root radius mass hm threshold).routing.toWalk
        (S.leaf price hp root radius mass hm threshold c)).cost effective := by
  unfold route
  erw [SelectedLinkWalk.cost_cast]
  rfl

theorem route_supported (c : {c : K // c ∈ S.ball root radius}) :
    (S.route price hp root radius mass hm threshold c).UsesOnly
      (S.selected price hp root radius mass hm threshold) :=
  (S.network price hp root mass hm).routeFor_usesOnly radius (F.rootLevel cluster S.trees root)
    (F.rootLevel_unique cluster S.trees root) (S.projection.dist root c.val)
    ((S.mem_ball_iff root radius c.val).mp c.property).2
    ⟨c.val,((S.mem_ball_iff root radius c.val).mp c.property).1,rfl⟩

theorem route_cost (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ S.trees →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W)
    (c : {c : K // c ∈ S.ball root radius}) :
    (S.route price hp root radius mass hm threshold c).cost effective ≤
      4*W*((S.packet price hp root radius mass hm threshold).tree.originHops threshold
        (S.leaf price hp root radius mass hm threshold c) : ℝ) + 8*W*radius := by
  let P := S.packet price hp root radius mass hm threshold
  have hb := (S.network price hp root mass hm).finish_costs (threshold := threshold) radius (F.rootLevel cluster S.trees root)
    effective (4*W) (8*W) (by positivity) (by positivity)
    (F.geometricNetwork_routeBounds cluster S.trees price hp root mass hm effective W hW full strict)
    (F.geometricNetwork_exceptionalBound cluster S.trees price hp root mass hm effective W hW strict)
  have hcost := P.routing.cost_le effective (4*W) (8*W) hb (S.leaf price hp root radius mass hm threshold c)
  have hfree := (S.network price hp root mass hm).finish_freeBound radius
    (F.rootLevel cluster S.trees root) (S.leaf price hp root radius mass hm threshold c)
  have hfreeR : (P.tree.freeCount (S.leaf price hp root radius mass hm threshold c) : ℝ) ≤ radius := by
    exact_mod_cast hfree
  unfold route
  erw [SelectedLinkWalk.cost_cast]
  exact hcost.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hfreeR (by positivity : 0 ≤ 8*W)))

theorem packet_costBounds (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ S.trees →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W) :
    (S.packet price hp root radius mass hm threshold).routing.CostBounds effective (4*W) (8*W) :=
  (S.network price hp root mass hm).finish_costs radius (F.rootLevel cluster S.trees root)
    effective (4*W) (8*W) (by positivity) (by positivity)
    (F.geometricNetwork_routeBounds cluster S.trees price hp root mass hm effective W hW full strict)
    (F.geometricNetwork_exceptionalBound cluster S.trees price hp root mass hm effective W hW strict)

theorem packet_freeBound : (S.packet price hp root radius mass hm threshold).FreeBound radius :=
  (S.network price hp root mass hm).finish_freeBound radius (F.rootLevel cluster S.trees root)

theorem golden_route_cost (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ S.trees →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W)
    (c : {c : K // c ∈ S.ball root radius}) :
    (S.route price hp root radius (fun _ => 1) (fun _ => by norm_num) φ c).cost effective ≤
      4*W*(Real.log (Fintype.card K) / Real.log φ) + 8*W*radius := by
  let P := S.packet price hp root radius (fun _ => 1) (fun _ => by norm_num) φ
  have hu : ∀ l : P.tree.Leaf, P.tree.initialMass l = 1 := by
    intro l
    obtain ⟨c,rfl⟩ := (S.leafEquiv price hp root radius (fun _ => 1) (fun _ => by norm_num) φ).surjective l
    exact S.leaf_mass price hp root radius (fun _ => 1) (fun _ => by norm_num) φ c
  have hb := P.golden_cost_le hu effective (4*W) (8*W) (by positivity) (by positivity)
    (S.packet_costBounds price hp root radius _ _ φ effective W hW full strict) radius
    (S.packet_freeBound price hp root radius _ _ φ)
    (S.leaf price hp root radius _ _ φ c)
  have hcard : (0 : ℝ) < (S.ball root radius).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨root,root_mem_bfsBall S.projection root radius⟩
  have hlog := Real.log_le_log hcard
    (by exact_mod_cast Finset.card_le_univ (S.ball root radius) : ((S.ball root radius).card : ℝ) ≤ Fintype.card K)
  have hdiv := div_le_div_of_nonneg_right hlog (Real.log_pos Real.one_lt_goldenRatio).le
  rw [S.packet_card] at hb
  unfold route
  erw [SelectedLinkWalk.cost_cast]
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 4*W)) (le_refl _))

#print axioms leafEquiv
#print axioms golden_route_cost

end TreeFamily.CoverState
end
end BuyAtBulkTight.Spanner
