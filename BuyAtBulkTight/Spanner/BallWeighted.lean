import BuyAtBulkTight.Spanner.BallPackets
import BuyAtBulkTight.Spanner.BallBuying
import BuyAtBulkTight.Spanner.EndpointWeights
import BuyAtBulkTight.Spanner.CoverAssembly

set_option autoImplicit false

/-!
# The concrete weighted-ball construction

Endpoint weights retain original request indices and multiplicities. Padding
is performed over the full cluster type, and the actual threshold-two packet
algorithm is run with these masses. If the total endpoint weight is zero,
the same construction uses unit masses. No sign condition is imposed on the
effective route costs.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace WeightedBallMass
variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

def choose (weight : K → ℝ) (c : K) : ℝ :=
  if 0 < Meeting.total weight then Padding.paddedMass weight c else 1

omit [Nonempty K] in
theorem positive (weight : K → ℝ) (nonneg : ∀ c, 0 ≤ weight c) : ∀ c, 0 < choose weight c := by
  intro c
  letI : Nonempty K := ⟨c⟩
  unfold choose
  split_ifs with positive
  · exact Padding.paddedMass_pos weight nonneg positive c
  · norm_num

theorem weight_le (weight : K → ℝ) (nonneg : ∀ c, 0 ≤ weight c) (c : K) :
    weight c ≤ choose weight c := by
  unfold choose
  split_ifs with positive
  · exact Padding.weight_le_paddedMass weight positive.le c
  · have small := (Meeting.le_total weight nonneg c).trans (le_of_not_gt positive)
    linarith

theorem total_eq (weight : K → ℝ) (positive : 0 < Meeting.total weight) :
    Meeting.total (choose weight) = (1025 / 1024 : ℝ) * Meeting.total weight := by
  have hc : choose weight = Padding.paddedMass weight := funext (fun _ => if_pos positive)
  rw [hc]
  exact Padding.total_paddedMass weight

theorem zero_of_total_not_pos (weight : K → ℝ) (nonneg : ∀ c, 0 ≤ weight c)
    (not_pos : ¬0 < Meeting.total weight) : ∀ c, weight c = 0 := by
  intro c
  exact le_antisymm ((Meeting.le_total weight nonneg c).trans (le_of_not_gt not_pos)) (nonneg c)

end WeightedBallMass

namespace TreeFamily.CoverState
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
  (S : F.CoverState cluster) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (root : K) (radius : ℕ)

theorem weighted_root_cost_le (mass : K → ℝ) (hm : ∀ c, 0 < mass c)
    (weight : K → ℝ) (nonneg : ∀ c, 0 ≤ weight c) (subweight : ∀ c, weight c ≤ mass c)
    (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ S.trees →
      (F.bottleneck price e < price (F.source e) ∨ F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W) :
    (∑ c : {c : K // c ∈ S.ball root radius}, weight c.val *
      (S.route price hp root radius mass hm 2 c).cost effective) ≤
      4*W*((∑ c ∈ S.ball root radius, mass c) *
        (Real.log (S.ball root radius).card / Real.log 2)) +
      8*W*radius*(∑ c ∈ S.ball root radius, weight c) := by
  let P := S.packet price hp root radius mass hm 2
  let equiv := S.leafEquiv price hp root radius mass hm 2
  let leafWeight : P.tree.Leaf → ℝ := fun terminal => weight (equiv.symm terminal).val
  have leaf_nonneg : ∀ terminal, 0 ≤ leafWeight terminal := fun terminal => nonneg _
  have leaf_subweight : ∀ terminal, leafWeight terminal ≤ P.tree.initialMass terminal := by
    intro terminal
    obtain ⟨c, rfl⟩ := equiv.surjective terminal
    simp only [leafWeight, Equiv.symm_apply_apply]
    exact (subweight c.val).trans_eq (S.leaf_mass price hp root radius mass hm 2 c).symm
  have work := P.weighted_cost_le leafWeight leaf_nonneg leaf_subweight effective (4*W) (8*W)
    (by positivity) (by positivity)
    (S.packet_costBounds price hp root radius mass hm 2 effective W hW full strict)
    radius (S.packet_freeBound price hp root radius mass hm 2)
  have sum_work : (∑ c : {c : K // c ∈ S.ball root radius}, weight c.val *
      (S.route price hp root radius mass hm 2 c).cost effective) =
      ∑ terminal, leafWeight terminal * (P.routing.toWalk terminal).cost effective := by
    calc
      _ = ∑ c, leafWeight (equiv c) * (P.routing.toWalk (equiv c)).cost effective := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [S.route_cost_eq]
        change weight c.val * _ = weight (equiv.symm (equiv c)).val * _
        rw [Equiv.symm_apply_apply]
        rfl
      _ = _ := equiv.sum_comp (fun terminal => leafWeight terminal * (P.routing.toWalk terminal).cost effective)
  have sum_weight : Meeting.total leafWeight = ∑ c ∈ S.ball root radius, weight c := by
    rw [Meeting.total, ← equiv.sum_comp leafWeight]
    simp only [leafWeight, Equiv.symm_apply_apply]
    rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach]
  rw [sum_work]
  simpa only [P, S.packet_mass, S.packet_card, sum_weight] using work

theorem weighted_root_global_cost_le (weight : K → ℝ) (nonneg : ∀ c, 0 ≤ weight c)
    (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ S.trees →
      (F.bottleneck price e < price (F.source e) ∨ F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W) :
    (∑ c : {c : K // c ∈ S.ball root radius}, weight c.val *
      (S.route price hp root radius (WeightedBallMass.choose weight)
        (WeightedBallMass.positive weight nonneg) 2 c).cost effective) ≤
      Meeting.total weight * W *
        (8*radius + 4*(1025/1024 : ℝ)*(Real.log (Fintype.card K)/Real.log 2)) := by
  letI : Nonempty K := ⟨root⟩
  by_cases positive : 0 < Meeting.total weight
  · have local_bound := S.weighted_root_cost_le price hp root radius
      (WeightedBallMass.choose weight) (WeightedBallMass.positive weight nonneg)
      weight nonneg (WeightedBallMass.weight_le weight nonneg) effective W hW full strict
    have mass_le : (∑ c ∈ S.ball root radius, WeightedBallMass.choose weight c) ≤
        (1025/1024 : ℝ)*Meeting.total weight := by
      rw [← WeightedBallMass.total_eq weight positive]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun c _ _ => (WeightedBallMass.positive weight nonneg c).le)
    have weight_le : (∑ c ∈ S.ball root radius, weight c) ≤ Meeting.total weight :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => nonneg c)
    have mass_nonneg : 0 ≤ ∑ c ∈ S.ball root radius, WeightedBallMass.choose weight c :=
      Finset.sum_nonneg (fun c _ => (WeightedBallMass.positive weight nonneg c).le)
    have card_pos : (0 : ℝ) < (S.ball root radius).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨root, root_mem_bfsBall S.projection root radius⟩
    have log_le := div_le_div_of_nonneg_right
      (Real.log_le_log card_pos (by exact_mod_cast Finset.card_le_univ (S.ball root radius) :
        ((S.ball root radius).card : ℝ) ≤ Fintype.card K))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have log_nonneg : 0 ≤ Real.log (Fintype.card K) / Real.log 2 := by
      apply div_nonneg
      · apply Real.log_nonneg
        exact_mod_cast Fintype.card_pos
      · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have entropy_le : (∑ c ∈ S.ball root radius, WeightedBallMass.choose weight c) *
        (Real.log (S.ball root radius).card / Real.log 2) ≤
        ((1025/1024 : ℝ)*Meeting.total weight) * (Real.log (Fintype.card K)/Real.log 2) := by
      exact (mul_le_mul_of_nonneg_left log_le mass_nonneg).trans
        (mul_le_mul_of_nonneg_right mass_le log_nonneg)
    apply local_bound.trans
    calc
      _ ≤ 4*W*(((1025/1024 : ℝ)*Meeting.total weight) *
            (Real.log (Fintype.card K)/Real.log 2)) + 8*W*radius*Meeting.total weight :=
        add_le_add (mul_le_mul_of_nonneg_left entropy_le (by positivity))
          (mul_le_mul_of_nonneg_left weight_le (by positivity))
      _ = _ := by ring
  · have zero := WeightedBallMass.zero_of_total_not_pos weight nonneg positive
    have total_zero : Meeting.total weight = 0 := Finset.sum_eq_zero (fun c _ => zero c)
    simp only [zero, zero_mul, Finset.sum_const_zero, total_zero, le_refl]

end TreeFamily.CoverState

namespace TreeFamily.CoverBall
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
  {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster} (B : F.CoverBall cluster a gamma S)
  (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (left right : (t : Fin F.count) → Fin (F.occCount t))
  (w : Fin F.count → ℝ) (hw : ∀ t ∈ B.removed, 0 ≤ w t)

def endpointWeight : K → ℝ :=
  EndpointWeights.weight B.removed (fun t => cluster (F.occurrence t (left t)))
    (fun t => cluster (F.occurrence t (right t))) w

include hw in
theorem endpointWeight_nonneg : ∀ c, 0 ≤ B.endpointWeight left right w c :=
  EndpointWeights.nonneg B.removed _ _ w hw

def weightedMass : K → ℝ := WeightedBallMass.choose (B.endpointWeight left right w)

include hw in
theorem weightedMass_pos : ∀ c, 0 < B.weightedMass left right w c :=
  WeightedBallMass.positive _ (B.endpointWeight_nonneg left right w hw)

def weightedRoutes : F.BallRoutes cluster price hp B left right where
  selected := S.selected price hp B.root (B.radius+1) (B.weightedMass left right w)
    (B.weightedMass_pos left right w hw) 2
  in_trees := S.selected_in_trees price hp B.root (B.radius+1) (B.weightedMass left right w)
    (B.weightedMass_pos left right w hw) 2
  route t ht :=
    (S.route price hp B.root (B.radius+1) (B.weightedMass left right w)
      (B.weightedMass_pos left right w hw) 2
      ⟨cluster (F.occurrence t (left t)), B.removed_outer t ht (left t)⟩).append
    (S.route price hp B.root (B.radius+1) (B.weightedMass left right w)
      (B.weightedMass_pos left right w hw) 2
      ⟨cluster (F.occurrence t (right t)), B.removed_outer t ht (right t)⟩).reverse
  supported t ht := SelectedLinkWalk.usesOnly_append
    (S.route_supported price hp B.root (B.radius+1) (B.weightedMass left right w)
      (B.weightedMass_pos left right w hw) 2 _)
    (SelectedLinkWalk.usesOnly_reverse
      (S.route_supported price hp B.root (B.radius+1) (B.weightedMass left right w)
        (B.weightedMass_pos left right w hw) 2 _))
  buying := S.selected_buying price hp B.root (B.radius+1) (B.weightedMass left right w)
    (B.weightedMass_pos left right w hw) 2

def weightedRootCost (effective : F.Link → ℝ) (c : K) : ℝ :=
  if hc : c ∈ B.outer then
    (S.route price hp B.root (B.radius+1) (B.weightedMass left right w)
      (B.weightedMass_pos left right w hw) 2 ⟨c,hc⟩).cost effective
  else 0

theorem weighted_route_cost (effective : F.Link → ℝ) (t : Fin F.count) (ht : t ∈ B.removed) :
    ((B.weightedRoutes price hp left right w hw).route t ht).cost effective =
      B.weightedRootCost price hp left right w hw effective (cluster (F.occurrence t (left t))) +
      B.weightedRootCost price hp left right w hw effective (cluster (F.occurrence t (right t))) := by
  simp only [weightedRoutes, SelectedLinkWalk.cost_append, SelectedLinkWalk.cost_reverse,
    weightedRootCost, dif_pos (B.removed_outer t ht (left t)), dif_pos (B.removed_outer t ht (right t))]

set_option backward.isDefEq.respectTransparency false in
theorem weighted_root_sum_eq (effective : F.Link → ℝ) :
    (∑ c : {c : K // c ∈ B.outer}, B.endpointWeight left right w c.val *
      (S.route price hp B.root (B.radius+1) (B.weightedMass left right w)
        (B.weightedMass_pos left right w hw) 2 c).cost effective) =
      ∑ t : {t : Fin F.count // t ∈ B.removed}, w t.val *
        ((B.weightedRoutes price hp left right w hw).route t.val t.property).cost effective := by
  calc
    _ = ∑ c : {c : K // c ∈ B.outer}, B.endpointWeight left right w c.val *
        B.weightedRootCost price hp left right w hw effective c.val := by
      apply Finset.sum_congr rfl
      intro c hc
      simp only [weightedRootCost, dif_pos c.property]
      rfl
    _ = ∑ c ∈ B.outer, B.endpointWeight left right w c *
        B.weightedRootCost price hp left right w hw effective c := by
      rw [Finset.sum_coe_sort_eq_attach]
      exact Finset.sum_attach B.outer (fun c => B.endpointWeight left right w c *
        B.weightedRootCost price hp left right w hw effective c)
    _ = ∑ t ∈ B.removed, w t *
        (B.weightedRootCost price hp left right w hw effective (cluster (F.occurrence t (left t))) +
         B.weightedRootCost price hp left right w hw effective (cluster (F.occurrence t (right t)))) :=
      EndpointWeights.weighted_sum_on B.removed _ _ w
        (B.weightedRootCost price hp left right w hw effective) B.outer
        (fun t ht => B.removed_outer t ht (left t))
        (fun t ht => B.removed_outer t ht (right t))
    _ = _ := by
      symm
      calc
        _ = ∑ t : {t : Fin F.count // t ∈ B.removed}, w t.val *
            (B.weightedRootCost price hp left right w hw effective (cluster (F.occurrence t.val (left t.val))) +
             B.weightedRootCost price hp left right w hw effective (cluster (F.occurrence t.val (right t.val)))) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [B.weighted_route_cost]
        _ = _ := by
          rw [Finset.sum_coe_sort_eq_attach]
          exact Finset.sum_attach B.removed (fun t => w t *
            (B.weightedRootCost price hp left right w hw effective (cluster (F.occurrence t (left t))) +
             B.weightedRootCost price hp left right w hw effective (cluster (F.occurrence t (right t)))))

set_option backward.isDefEq.respectTransparency false in
theorem weightedRoutes_cost_le (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ S.trees →
      (F.bottleneck price e < price (F.source e) ∨ F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W) :
    (∑ t : {t : Fin F.count // t ∈ B.removed}, w t.val *
      ((B.weightedRoutes price hp left right w hw).route t.val t.property).cost effective) ≤
      (∑ t ∈ B.removed, w t) * W *
        (16*(B.radius+1) + 8*(1025/1024 : ℝ)*(Real.log (Fintype.card K)/Real.log 2)) := by
  have root_bound := S.weighted_root_global_cost_le price hp B.root (B.radius+1)
    (B.endpointWeight left right w) (B.endpointWeight_nonneg left right w hw)
    effective W hW full strict
  have total : Meeting.total (B.endpointWeight left right w) = 2*∑ t ∈ B.removed, w t :=
    EndpointWeights.total B.removed _ _ w
  calc
    _ = _ := (B.weighted_root_sum_eq price hp left right w hw effective).symm
    _ ≤ Meeting.total (B.endpointWeight left right w) * W *
        (8*(B.radius+1) + 4*(1025/1024 : ℝ)*(Real.log (Fintype.card K)/Real.log 2)) := by
      simpa only [Nat.cast_add, Nat.cast_one, weightedMass, outer] using root_bound
    _ = _ := by rw [total]; ring

#print axioms weightedRoutes_cost_le

end TreeFamily.CoverBall
end
end BuyAtBulkTight.Spanner
