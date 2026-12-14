import BuyAtBulkTight.Spanner.BucketLifting

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] {F : TreeFamily C}

structure PartialRequestRouting (F : TreeFamily C) (levels : List ℝ)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) where
  selected : Finset F.Link
  route : ∀ t, F.label t ∈ levels →
    SelectedLinkWalk F.pointLinks (F.occurrence t (left t)) (F.occurrence t (right t))
  supported : ∀ t ht, (route t ht).UsesOnly selected

namespace PartialRequestRouting
variable {levels : List ℝ} {left right : (t : Fin F.count) → Fin (F.occCount t)}

def augmented (R : PartialRequestRouting F levels left right) (length : F.Link → ℝ)
    (allowance : C → ℝ) (t : Fin F.count) (ht : F.label t ∈ levels) : ℝ :=
  cost length (R.route t ht) + allowance (F.occurrence t (left t)) + allowance (F.occurrence t (right t))

noncomputable def prepend {price allowance : C → ℝ} {length : F.Link → ℝ}
    {hp : ∀ c, 0 ≤ price c} {previous P W : ℝ}
    (S : F.MergeState price allowance length hp previous P)
    (R : PartialRequestRouting F levels left right) (included : S.selected ⊆ R.selected)
    (selected : Finset F.Link)
    (route : ∀ t ∈ F.lengthBucket W, SelectedLinkWalk (F.clusterLinkSystem S.cluster)
      (S.cluster (F.occurrence t (left t))) (S.cluster (F.occurrence t (right t))))
    (supported : ∀ t ht, (route t ht).UsesOnly selected) :
    PartialRequestRouting F (W :: levels) left right where
  selected := R.selected ∪ selected
  route := fun t ht =>
    if he : F.label t = W then
      S.liftRequest t (left t) (right t) (route t ((F.mem_lengthBucket t W).mpr he))
    else R.route t ((List.mem_cons.mp ht).resolve_left he)
  supported := by
    intro t ht
    split
    · apply usesOnly_mono (S.liftRequest_supported t (left t) (right t) _ selected (supported t _))
      exact Finset.union_subset_union included (Finset.Subset.refl _)
    · exact usesOnly_mono (R.supported t _) Finset.subset_union_left

theorem prepend_included {price allowance : C → ℝ} {length : F.Link → ℝ}
    {hp : ∀ c, 0 ≤ price c} {previous P W : ℝ}
    (S : F.MergeState price allowance length hp previous P)
    (R : PartialRequestRouting F levels left right) (included : S.selected ⊆ R.selected)
    (selected : Finset F.Link)
    (route : ∀ t ∈ F.lengthBucket W, SelectedLinkWalk (F.clusterLinkSystem S.cluster)
      (S.cluster (F.occurrence t (left t))) (S.cluster (F.occurrence t (right t))))
    (supported : ∀ t ht, (route t ht).UsesOnly selected) :
    S.selected ⊆ (R.prepend S included selected route supported).selected :=
  included.trans Finset.subset_union_left

end PartialRequestRouting
end TreeFamily
end BuyAtBulkTight.Spanner
