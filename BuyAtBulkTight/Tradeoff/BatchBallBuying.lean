import BuyAtBulkTight.Tradeoff.BatchNetworkBuying
import BuyAtBulkTight.Spanner.BallBuying

set_option autoImplicit false

namespace BuyAtBulkTight.Tradeoff.BatchBall
open Spanner
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
  (S : F.CoverState cluster) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (root : K) (radius : ℕ) (g : ℝ) (hg : 1 < g)

theorem selected_in_trees :
    ∀ e ∈ BatchNetwork.selected (S.network price hp root (fun _ => 1) (fun _ => by norm_num))
      g hg radius 0, e.1 ∈ S.trees := by
  apply BatchNetwork.selected_property
    (S.network price hp root (fun _ => 1) (fun _ => by norm_num)) g hg
    (fun e : F.Link => e.1 ∈ S.trees)
  · intro d i origin current before
    exact (F.geometricLayerData S.trees cluster price hp root d).shortcut_in_bucket i origin current before
  · intro d e he
    exact (F.geometricLayerData S.trees cluster price hp root d).preselected_in_bucket e he

theorem selected_buying :
    (∑ e ∈ BatchNetwork.selected (S.network price hp root (fun _ => 1) (fun _ => by norm_num))
      g hg radius 0, F.bottleneck price e) ≤
      g^2 * ∑ c ∈ S.ball root radius, (F.activityNN S.trees cluster price hp c : ℝ) := by
  let N := S.network price hp root (fun _ => 1) (fun _ => by norm_num)
  let budget := fun d => g^2 * ∑ c : F.LayerVertex S.trees cluster root (d+1),
    (F.activityNN S.trees cluster price hp c.val : ℝ)
  have hg2 : 1 ≤ g^2 := by nlinarith
  have hbudget : ∀ d, LayerNetwork.setCost (F.bottleneck price) (N.layer d).preselected +
      g^2*(∑ i, (N.layer d).plans.activity i) ≤ budget d := by
    intro d
    let D := F.geometricLayerData S.trees cluster price hp root d
    have hbase : LayerNetwork.setCost (F.bottleneck price) D.packetLayer.preselected +
        (∑ i, D.packetLayer.plans.activity i) ≤
        ∑ c : F.LayerVertex S.trees cluster root (d+1),
          (F.activityNN S.trees cluster price hp c.val : ℝ) := by
      have h := add_le_add D.preselected_cost_le (le_refl (∑ i, D.plans.activity i))
      apply h.trans_eq
      rw [add_comm]
      exact D.layer_activity_sum
    have hnonneg : 0 ≤ LayerNetwork.setCost (F.bottleneck price) D.packetLayer.preselected :=
      Finset.sum_nonneg (fun e _ => walkBottleneck_nonneg _ _)
    have scaled := mul_le_mul_of_nonneg_left hbase (sq_nonneg g)
    change LayerNetwork.setCost (F.bottleneck price) D.packetLayer.preselected +
      g^2*(∑ i, D.packetLayer.plans.activity i) ≤ _
    dsimp only [budget]
    nlinarith
  have hcost := BatchNetwork.selected_cost_le_of_layerBudget N g hg
    (F.bottleneck price) (fun e => walkBottleneck_nonneg _ _) (fun _ => rfl)
    budget hbudget radius 0
  rw [LayerNetwork.budgetSum_eq_sum] at hcost
  simp only [Nat.zero_add] at hcost
  dsimp only [budget] at hcost
  rw [← Finset.mul_sum] at hcost
  have hsum := S.sum_layers_eq_ball root radius
    (fun c => (F.activityNN S.trees cluster price hp c : ℝ))
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.val_zero, Fin.val_succ] at hsum
  have hzero : 0 ≤ ∑ c : F.LayerVertex S.trees cluster root 0,
      (F.activityNN S.trees cluster price hp c.val : ℝ) :=
    Finset.sum_nonneg (fun c _ => (F.activityNN S.trees cluster price hp c.val).property)
  change (∑ e ∈ BatchNetwork.selected N g hg radius 0, F.bottleneck price e) ≤
    g^2 * ∑ i : Fin radius, ∑ c : F.LayerVertex S.trees cluster root (i.val+1),
      (F.activityNN S.trees cluster price hp c.val : ℝ) at hcost
  change (∑ c : F.LayerVertex S.trees cluster root 0,
      (F.activityNN S.trees cluster price hp c.val : ℝ)) +
    (∑ i : Fin radius, ∑ c : F.LayerVertex S.trees cluster root (i.val+1),
      (F.activityNN S.trees cluster price hp c.val : ℝ)) = _ at hsum
  apply hcost.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg g)
  linarith

#print axioms selected_buying

end
end BuyAtBulkTight.Tradeoff.BatchBall
