import BuyAtBulkTight.Spanner.MergeState

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
variable {C : Type} [Fintype C] [DecidableEq C]
namespace TreeFamily
variable {F : TreeFamily C}

theorem distinct_merge_active (F : TreeFamily C) (bucket : Finset (Fin F.count))
    (cluster : C → C) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (leaves : Finset C)
    (hsep : ∀ c ∈ leaves, firstNeighbor (F.candidateOrder bucket cluster price hp) c ∉ leaves)
    (a b : C) (hne : a ≠ b)
    (heq : mergeMap leaves (firstNeighbor (F.candidateOrder bucket cluster price hp)) a =
      mergeMap leaves (firstNeighbor (F.candidateOrder bucket cluster price hp)) b) :
    F.BucketActive bucket cluster a ∧ F.BucketActive bucket cluster b := by
  let center := firstNeighbor (F.candidateOrder bucket cluster price hp)
  have hleaf : ∀ c ∈ leaves,
      F.BucketActive bucket cluster c ∧ F.BucketActive bucket cluster (center c) := by
    intro c hc
    apply F.chosen_neighbor_active bucket cluster price hp c
    intro he
    exact hsep c hc (he.symm ▸ hc)
  by_cases ha : a ∈ leaves
  · have haa := hleaf a ha
    by_cases hb : b ∈ leaves
    · exact ⟨haa.1,(hleaf b hb).1⟩
    · have hcb : center a = b := by simpa only [mergeMap,ite_eq_left ha,ite_eq_right hb] using heq
      exact ⟨haa.1,hcb ▸ haa.2⟩
  · by_cases hb : b ∈ leaves
    · have hbb := hleaf b hb
      have hac : a = center b := by simpa only [mergeMap,ite_eq_right ha,ite_eq_left hb] using heq
      exact ⟨hac.symm ▸ hbb.2,hbb.1⟩
    · exact False.elim (hne (by simpa only [mergeMap,ite_eq_right ha,ite_eq_right hb] using heq))

def mergeWithin (cluster : C → C)
    (old : ∀ x y, cluster x = cluster y → SelectedLinkWalk F.pointLinks x y)
    (leaves : Finset C) (center : C → C)
    (R : StarConnections (F.projectedLinks cluster) leaves center)
    (x y : C) (heq : mergeMap leaves center (cluster x) = mergeMap leaves center (cluster y)) :
    SelectedLinkWalk F.pointLinks x y :=
  if h : cluster x = cluster y then old x y h else
    liftClusters old (R.connection (cluster x) (cluster y) heq) x y rfl rfl

theorem mergeWithin_self_cost (cluster : C → C)
    (old : ∀ x y, cluster x = cluster y → SelectedLinkWalk F.pointLinks x y)
    (length : F.Link → ℝ) (hself : ∀ x h, cost length (old x x h) = 0)
    (leaves : Finset C) (center : C → C)
    (R : StarConnections (F.projectedLinks cluster) leaves center) (x : C) (h) :
    cost length (mergeWithin cluster old leaves center R x x h) = 0 := by
  unfold mergeWithin
  rw [dif_pos rfl]
  exact hself x _

theorem mergeWithin_supported (cluster : C → C)
    (old : ∀ x y, cluster x = cluster y → SelectedLinkWalk F.pointLinks x y)
    (oldSelected : Finset F.Link) (hold : ∀ x y h, (old x y h).UsesOnly oldSelected)
    (leaves : Finset C) (center : C → C)
    (R : StarConnections (F.projectedLinks cluster) leaves center)
    (x y : C) (heq : mergeMap leaves center (cluster x) = mergeMap leaves center (cluster y)) :
    (mergeWithin cluster old leaves center R x y heq).UsesOnly (oldSelected ∪ R.selected) := by
  unfold mergeWithin
  split
  · exact usesOnly_mono (hold x y _) Finset.subset_union_left
  · apply liftClusters_supported old (oldSelected ∪ R.selected)
    · intro x y h
      exact usesOnly_mono (hold x y h) Finset.subset_union_left
    · exact usesOnly_mono (R.connection_supported _ _ heq) Finset.subset_union_right

theorem mergeWithin_distinct_bound (cluster : C → C)
    (old : ∀ x y, cluster x = cluster y → SelectedLinkWalk F.pointLinks x y)
    (length : F.Link → ℝ) (allowance : C → ℝ) (active : C → Prop)
    (W : ℝ) (hW : 0 ≤ W)
    (hold : ∀ x y h, active (cluster x) →
      cost length (old x y h) + allowance x + allowance y ≤ 2*W)
    (leaves : Finset C) (center : C → C)
    (R : StarConnections (F.projectedLinks cluster) leaves center)
    (hends : ∀ e ∈ R.selected, active (cluster (F.source e)) ∧ active (cluster (F.target e)))
    (hlink : ∀ e ∈ R.selected, length e ≤ 3*W + allowance (F.source e) + allowance (F.target e))
    (x y : C) (hne : cluster x ≠ cluster y)
    (heq : mergeMap leaves center (cluster x) = mergeMap leaves center (cluster y))
    (hy : active (cluster y)) :
    cost length (mergeWithin cluster old leaves center R x y heq) + allowance x + allowance y ≤ 12*W := by
  let route := R.connection (cluster x) (cluster y) heq
  have hroute : route.UsesOnly R.selected := R.connection_supported _ _ heq
  have hbound := liftClusters_cost_on old length allowance active (2*W) (3*W) hold route
    ⟨hy,fun e he => hends e (hroute e he)⟩ (fun e he => hlink e (hroute e he)) x y rfl rfl
  have hshort : (route.length : ℝ) ≤ 2 := by exact_mod_cast R.connection_short _ _ heq
  unfold mergeWithin
  rw [dif_neg hne]
  change cost length (liftClusters old route x y rfl rfl) + allowance x + allowance y ≤ 12*W
  have hm := mul_le_mul_of_nonneg_right hshort (show 0 ≤ 2*W+3*W by linarith)
  have hn : 2*W + (route.length : ℝ)*(2*W+3*W) ≤ 12*W := by linarith
  exact hbound.trans hn

end TreeFamily
end BuyAtBulkTight.Spanner
