import BuyAtBulkTight.Spanner.PartialRouting
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] {F : TreeFamily C}
namespace PartialRequestRouting
variable {levels : List ℝ} {left right : (t : Fin F.count) → Fin (F.occCount t)}

noncomputable def partialValue (R : PartialRequestRouting F levels left right)
    (length : F.Link → ℝ) (allowance : C → ℝ) (t : Fin F.count) : ℝ :=
  if ht : F.label t ∈ levels then R.augmented length allowance t ht else 0

noncomputable def weightedCost (R : PartialRequestRouting F levels left right)
    (length : F.Link → ℝ) (allowance : C → ℝ) (weight : Fin F.count → ℝ) : ℝ :=
  ∑ t, weight t * R.partialValue length allowance t

noncomputable def targetSum (F : TreeFamily C) (levels : List ℝ)
    (factor : ℝ) (weight : Fin F.count → ℝ) : ℝ :=
  ∑ t, if F.label t ∈ levels then weight t * (factor * F.label t) else 0

theorem partialValue_prepend {price allowance : C → ℝ} {length : F.Link → ℝ}
    {hp : ∀ c, 0 ≤ price c} {previous P W : ℝ}
    (S : F.MergeState price allowance length hp previous P)
    (R : PartialRequestRouting F levels left right) (included : S.selected ⊆ R.selected)
    (selected : Finset F.Link)
    (route : ∀ t ∈ F.lengthBucket W, SelectedLinkWalk (F.clusterLinkSystem S.cluster)
      (S.cluster (F.occurrence t (left t))) (S.cluster (F.occurrence t (right t))))
    (supported : ∀ t ht, (route t ht).UsesOnly selected)
    (hW : W ∉ levels) (t : Fin F.count) :
    (R.prepend S included selected route supported).partialValue length allowance t =
      (if ht : t ∈ F.lengthBucket W then
        cost length (S.liftRequest t (left t) (right t) (route t ht)) +
          allowance (F.occurrence t (left t)) + allowance (F.occurrence t (right t))
       else 0) + R.partialValue length allowance t := by
  classical
  by_cases he : F.label t = W
  · have hn : F.label t ∉ levels := by simpa only [he] using hW
    simp [partialValue, augmented, prepend, he, hn, hW]
  · by_cases ht : F.label t ∈ levels
    · simp [partialValue, augmented, prepend, he, ht]
    · simp [partialValue, augmented, prepend, he, ht]

theorem weightedCost_prepend {price allowance : C → ℝ} {length : F.Link → ℝ}
    {hp : ∀ c, 0 ≤ price c} {previous P W : ℝ}
    (S : F.MergeState price allowance length hp previous P)
    (R : PartialRequestRouting F levels left right) (included : S.selected ⊆ R.selected)
    (selected : Finset F.Link)
    (route : ∀ t ∈ F.lengthBucket W, SelectedLinkWalk (F.clusterLinkSystem S.cluster)
      (S.cluster (F.occurrence t (left t))) (S.cluster (F.occurrence t (right t))))
    (supported : ∀ t ht, (route t ht).UsesOnly selected)
    (hW : W ∉ levels) (weight : Fin F.count → ℝ) :
    (R.prepend S included selected route supported).weightedCost length allowance weight =
      (∑ t : F.lengthBucket W, weight t.val *
        (cost length (S.liftRequest t.val (left t.val) (right t.val) (route t.val t.property)) +
          allowance (F.occurrence t.val (left t.val)) + allowance (F.occurrence t.val (right t.val)))) +
      R.weightedCost length allowance weight := by
  classical
  unfold weightedCost
  simp_rw [partialValue_prepend S R included selected route supported hW]
  conv_lhs => simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [mul_dite, mul_zero]
  symm
  apply Finset.sum_attach_eq_sum_dite

theorem targetSum_cons (W : ℝ) (hW : W ∉ levels) (factor : ℝ) (weight : Fin F.count → ℝ) :
    targetSum F (W :: levels) factor weight =
      (∑ t ∈ F.lengthBucket W, weight t * (factor * W)) + targetSum F levels factor weight := by
  classical
  unfold targetSum lengthBucket
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases he : F.label t = W
  · have hn : F.label t ∉ levels := by simpa only [he] using hW
    simp [he, hn, hW]
  · by_cases hmem : F.label t ∈ levels <;> simp [he, hmem]

end PartialRequestRouting
end TreeFamily
end BuyAtBulkTight.Spanner
