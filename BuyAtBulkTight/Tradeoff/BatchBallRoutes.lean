import BuyAtBulkTight.Tradeoff.BatchBallBounds
import BuyAtBulkTight.Tradeoff.BatchBallBuying
import BuyAtBulkTight.Tradeoff.BatchCoverAssembly

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner.TreeFamily.CoverBall
open scoped BigOperators
open BuyAtBulkTight.Tradeoff
noncomputable section
attribute [local instance] Classical.propDecidable
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
  {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster}
  (B : F.CoverBall cluster a gamma S)
  (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (g : ℝ) (hg : 1 < g)
  (left right : (t : Fin F.count) → Fin (F.occCount t))

def batchRoutes : F.TradeoffBallRoutes cluster g price hp B left right where
  selected := BatchBall.selected S price hp B.root (B.radius+1) g hg
  in_trees := BatchBall.selected_in_trees S price hp B.root (B.radius+1) g hg
  route t ht :=
    (BatchBall.route S price hp B.root (B.radius+1) g hg
      ⟨cluster (F.occurrence t (left t)),B.removed_outer t ht (left t)⟩).append
    (BatchBall.route S price hp B.root (B.radius+1) g hg
      ⟨cluster (F.occurrence t (right t)),B.removed_outer t ht (right t)⟩).reverse
  supported t ht := SelectedLinkWalk.usesOnly_append
    (BatchBall.route_supported S price hp B.root (B.radius+1) g hg _)
    (SelectedLinkWalk.usesOnly_reverse (BatchBall.route_supported S price hp B.root (B.radius+1) g hg _))
  buying := BatchBall.selected_buying S price hp B.root (B.radius+1) g hg

theorem batchRoutes_cost (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 5*W)
    (t : Fin F.count) (ht : t ∈ B.removed) :
    ((B.batchRoutes price hp g hg left right).route t ht).cost effective ≤
      W*(20*((B.radius+1 : ℕ) : ℝ) + 20*(Real.log (Fintype.card K)/Real.log g)) := by
  have hl := BatchBall.route_cost S price hp B.root (B.radius+1) g hg effective W hW full
    ⟨cluster (F.occurrence t (left t)),B.removed_outer t ht (left t)⟩
  have hr := BatchBall.route_cost S price hp B.root (B.radius+1) g hg effective W hW full
    ⟨cluster (F.occurrence t (right t)),B.removed_outer t ht (right t)⟩
  change SelectedLinkWalk.cost effective (SelectedLinkWalk.append _ (SelectedLinkWalk.reverse _)) ≤ _
  rw [SelectedLinkWalk.cost_append,SelectedLinkWalk.cost_reverse]
  nlinarith

#print axioms batchRoutes
#print axioms batchRoutes_cost

end
end BuyAtBulkTight.Spanner.TreeFamily.CoverBall
