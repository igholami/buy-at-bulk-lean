import BuyAtBulkTight.Spanner.BallPackets
import BuyAtBulkTight.Spanner.NetworkBuying
import BuyAtBulkTight.Spanner.NetworkMembership

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem LayerNetwork.budgetSum_eq_sum (budget : ℕ → ℝ) (fuel depth : ℕ) :
    LayerNetwork.budgetSum budget fuel depth = ∑ i : Fin fuel, budget (depth+i.val) := by
  induction fuel generalizing depth with
  | zero => simp [LayerNetwork.budgetSum]
  | succ fuel ih =>
    rw [LayerNetwork.budgetSum, ih, Fin.sum_univ_succ]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

namespace TreeFamily.CoverState
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
  (S : F.CoverState cluster) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (root : K) (radius : ℕ) (mass : K → ℝ) (hm : ∀ c, 0 < mass c) (threshold : ℝ)

theorem selected_in_trees : ∀ e ∈ S.selected price hp root radius mass hm threshold, e.1 ∈ S.trees := by
  apply (S.network price hp root mass hm).selected_property (fun e => e.1 ∈ S.trees)
  · intro d i origin current before
    exact (F.geometricLayerData S.trees cluster price hp root d).shortcut_in_bucket i origin current before
  · intro d e he
    exact (F.geometricLayerData S.trees cluster price hp root d).preselected_in_bucket e he

theorem selected_buying :
    (∑ e ∈ S.selected price hp root radius mass hm threshold, F.bottleneck price e) ≤
      ∑ c ∈ S.ball root radius, (F.activityNN S.trees cluster price hp c : ℝ) := by
  let budget := fun d => ∑ c : F.LayerVertex S.trees cluster root (d+1),
    (F.activityNN S.trees cluster price hp c.val : ℝ)
  have hbudget : ∀ d, LayerNetwork.setCost (F.bottleneck price)
        ((S.network price hp root mass hm).layer d).preselected +
      (∑ i, ((S.network price hp root mass hm).layer d).plans.activity i) ≤ budget d := by
    intro d
    let D := F.geometricLayerData S.trees cluster price hp root d
    have h := add_le_add D.preselected_cost_le (le_refl (∑ i, D.plans.activity i))
    apply h.trans_eq
    rw [add_comm]
    exact D.layer_activity_sum
  have hcost := (S.network price hp root mass hm).selected_cost_le_of_layerBudget
    (threshold := threshold) (F.bottleneck price) (fun e => walkBottleneck_nonneg _ _)
    (fun _ => rfl) budget hbudget radius 0
  rw [LayerNetwork.budgetSum_eq_sum] at hcost
  have hsum := S.sum_layers_eq_ball root radius
    (fun c => (F.activityNN S.trees cluster price hp c : ℝ))
  rw [Fin.sum_univ_succ] at hsum
  have hzero : 0 ≤ ∑ c : F.LayerVertex S.trees cluster root 0,
      (F.activityNN S.trees cluster price hp c.val : ℝ) :=
    Finset.sum_nonneg (fun c _ => (F.activityNN S.trees cluster price hp c.val).property)
  simp only [Nat.zero_add] at hcost
  dsimp only [budget] at hcost
  simp only [Fin.val_zero, Fin.val_succ] at hsum
  change (∑ e ∈ S.selected price hp root radius mass hm threshold, F.bottleneck price e) ≤
    ∑ i : Fin radius, ∑ c : F.LayerVertex S.trees cluster root (i.val+1),
      (F.activityNN S.trees cluster price hp c.val : ℝ) at hcost
  change (∑ c : F.LayerVertex S.trees cluster root 0, (F.activityNN S.trees cluster price hp c.val : ℝ)) +
    (∑ i : Fin radius, ∑ c : F.LayerVertex S.trees cluster root (i.val+1),
      (F.activityNN S.trees cluster price hp c.val : ℝ)) = _ at hsum
  linarith

#print axioms selected_buying

end TreeFamily.CoverState
end
end BuyAtBulkTight.Spanner
