import BuyAtBulkTight.Spanner.CoverAssembly

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators goldenRatio
noncomputable section
attribute [local instance] Classical.propDecidable
namespace TreeFamily
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}

namespace CoverBall
variable {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster}
  (B : F.CoverBall cluster a gamma S)
  (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (left right : (t : Fin F.count) → Fin (F.occCount t))

def goldenRoutes : F.BallRoutes cluster price hp B left right where
  selected := S.selected price hp B.root (B.radius+1) (fun _ => 1) (fun _ => by norm_num) φ
  in_trees := S.selected_in_trees price hp B.root (B.radius+1) _ _ φ
  route t ht :=
    (S.route price hp B.root (B.radius+1) (fun _ => 1) (fun _ => by norm_num) φ
      ⟨cluster (F.occurrence t (left t)),B.removed_outer t ht (left t)⟩).append
    (S.route price hp B.root (B.radius+1) (fun _ => 1) (fun _ => by norm_num) φ
      ⟨cluster (F.occurrence t (right t)),B.removed_outer t ht (right t)⟩).reverse
  supported t ht := SelectedLinkWalk.usesOnly_append
    (S.route_supported price hp B.root (B.radius+1) _ _ φ _)
    (SelectedLinkWalk.usesOnly_reverse (S.route_supported price hp B.root (B.radius+1) _ _ φ _))
  buying := S.selected_buying price hp B.root (B.radius+1) _ _ φ

theorem goldenRoutes_cost (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ S.trees → effective e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ S.trees →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W)
    (t : Fin F.count) (ht : t ∈ B.removed) :
    ((B.goldenRoutes price hp left right).route t ht).cost effective ≤
      W*(16*((B.radius+1 : ℕ) : ℝ)+8*(Real.log (Fintype.card K)/Real.log φ)) := by
  have hl := S.golden_route_cost price hp B.root (B.radius+1) effective W hW full strict
    ⟨cluster (F.occurrence t (left t)),B.removed_outer t ht (left t)⟩
  have hr := S.golden_route_cost price hp B.root (B.radius+1) effective W hW full strict
    ⟨cluster (F.occurrence t (right t)),B.removed_outer t ht (right t)⟩
  change SelectedLinkWalk.cost effective (SelectedLinkWalk.append _ (SelectedLinkWalk.reverse _)) ≤ _
  rw [SelectedLinkWalk.cost_append,SelectedLinkWalk.cost_reverse]
  nlinarith

end CoverBall

def bucketRouteCertificate (bucket : Finset (Fin F.count)) (price allowance : C → ℝ)
    (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c) (W gamma : ℝ)
    (hW : 0 ≤ W) (hg : 1 < gamma)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    (full : ∀ e : F.Link, e.1 ∈ bucket → F.effectiveLength W length allowance e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ bucket →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → F.effectiveLength W length allowance e ≤ 4*W) :
    F.BucketRouteCertificate cluster bucket price allowance length hp W gamma left right := by
  let P := F.activityBucketCover cluster bucket price hp gamma hg
  let R := fun i : Fin P.balls.length => (P.entry i).2.goldenRoutes price hp left right
  refine {
    selected := P.routedSelected price hp left right R
    in_bucket := P.routed_in_trees price hp left right R
    route := P.routedRoute price hp left right R
    supported := P.routed_supported price hp left right R
    buying := (P.routed_buying price hp left right R).trans
      (F.activityBucketCover_budget cluster bucket price hp gamma hg)
    cost := ?_ }
  intro t ht
  let i := P.assignedIndex t ht
  have hsub : (P.entry i).1.trees ⊆ bucket := P.ball_trees_subset _ (P.entry_mem i)
  have hlocal := (P.entry i).2.goldenRoutes_cost price hp left right
    (F.effectiveLength W length allowance) W hW
    (fun e he => full e (hsub he)) (fun e he hs => strict e (hsub he) hs)
    t (P.assignedIndex_spec t ht)
  have hdepth := (P.entry i).2.outer_radius
  have hscaled := mul_le_mul_of_nonneg_left
    (show 16*((((P.entry i).2.radius+1 : ℕ) : ℝ)) + 8*(Real.log (Fintype.card K)/Real.log φ) ≤
      16*(1+Real.log (Fintype.card K)/Real.log gamma) + 8*(Real.log (Fintype.card K)/Real.log φ) by
        linarith) hW
  exact hlocal.trans hscaled

#print axioms bucketRouteCertificate

end TreeFamily
end
end BuyAtBulkTight.Spanner
