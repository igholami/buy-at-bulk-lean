import BuyAtBulkTight.Spanner.CoverAssembly

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace TreeFamily.CoverProcess
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C} {cluster : C → K}
  {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster}
  (P : F.CoverProcess cluster a gamma S) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (left right : (t : Fin F.count) → Fin (F.occCount t))
  (R : ∀ i : Fin P.balls.length, F.BallRoutes cluster price hp (P.entry i).2 left right)

theorem weighted_cost_identity (weight : Fin F.count → ℝ) (effective : F.Link → ℝ) :
    (∑ t : {t // t ∈ S.trees}, weight t.val *
      (P.routedRoute price hp left right R t.val t.property).cost effective) =
      ∑ i : Fin P.balls.length, ∑ t : {t // t ∈ (P.entry i).2.removed},
        weight t.val * ((R i).route t.val t.property).cost effective := by
  let f := fun t : Fin F.count => if ht : t ∈ S.trees then
    weight t * (P.routedRoute price hp left right R t ht).cost effective else 0
  have hstart : (∑ t : {t // t ∈ S.trees}, weight t.val *
      (P.routedRoute price hp left right R t.val t.property).cost effective) = ∑ t ∈ S.trees, f t := by
    rw [← Finset.sum_coe_sort S.trees f]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [f,dif_pos t.property]
  rw [hstart, ← P.sum_removed f]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_coe_sort (P.entry i).2.removed f]
  apply Finset.sum_congr rfl
  intro t ht
  have hmem := P.removed_in_start i t.val t.property
  simp only [f,dif_pos hmem]
  rw [P.routedRoute_eq_local price hp left right R i t.val t.property]

theorem weighted_cost_le (weight : Fin F.count → ℝ) (effective : F.Link → ℝ) (bound : ℝ)
    (local_bound : ∀ i : Fin P.balls.length,
      (∑ t : {t // t ∈ (P.entry i).2.removed}, weight t.val * ((R i).route t.val t.property).cost effective) ≤
        ∑ t ∈ (P.entry i).2.removed, weight t * bound) :
    (∑ t : {t // t ∈ S.trees}, weight t.val *
      (P.routedRoute price hp left right R t.val t.property).cost effective) ≤
      ∑ t ∈ S.trees, weight t * bound := by
  rw [P.weighted_cost_identity price hp left right R weight effective]
  exact (Finset.sum_le_sum (fun i _ => local_bound i)).trans_eq (P.sum_removed _)

end TreeFamily.CoverProcess
end
end BuyAtBulkTight.Spanner
