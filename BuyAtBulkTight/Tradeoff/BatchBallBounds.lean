import BuyAtBulkTight.Tradeoff.BatchBallPackets
import BuyAtBulkTight.Tradeoff.BatchBallGeometry

set_option autoImplicit false

namespace BuyAtBulkTight.Tradeoff.BatchBall
open Spanner
noncomputable section
attribute [local instance] Classical.propDecidable
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
  (S : F.CoverState cluster) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (root : K) (radius : ℕ) (g : ℝ) (hg : 1 < g)

theorem route_cost (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 5*W)
    (c : {c : K // c ∈ S.ball root radius}) :
    (route S price hp root radius g hg c).cost effective ≤
      10*W*(Real.log (Fintype.card K)/Real.log g) + 10*W*radius := by
  have hm : (packet S price hp root radius g hg).tree.mass ≤ (Fintype.card K : ℝ) := by
    rw [packet_mass]
    exact_mod_cast Finset.card_le_univ (S.ball root radius)
  have h := BatchNetwork.finish_leaf_cost (network S price hp root) g hg radius
    (F.rootLevel cluster S.trees root) effective (5*W) (10*W) (by positivity) (by positivity)
    (general_layer_bounds F cluster S.trees price hp root _ _ effective W hW full)
    (general_exceptional_bound F cluster S.trees price hp root _ _ effective W hW full)
    (leaf S price hp root radius g hg c) (leaf_mass S price hp root radius g hg c)
    (Fintype.card K) hm
  rw [route_cost_eq]
  exact h.trans_eq (by ring)

#print axioms route_cost

end
end BuyAtBulkTight.Tradeoff.BatchBall
