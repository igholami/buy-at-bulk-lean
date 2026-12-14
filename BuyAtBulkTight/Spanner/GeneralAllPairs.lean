import BuyAtBulkTight.Spanner.AllPairsFamily
import BuyAtBulkTight.Spanner.GeneralSpanner

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] (F : TreeFamily C)

noncomputable def allPairsOfGeneralCopyCertificate
    (price allowance : C → ℝ) (length : F.Link → ℝ) (gamma : ℝ)
    (R : F.allPairsFamily.GeneralPathSpannerCertificate price allowance (length ∘ F.copyLink)
      gamma F.copyLeft F.copyRight) :
    F.AllPairsSpannerCertificate price allowance length gamma (generalPathStretch gamma (Fintype.card C)) where
  selected := R.selected.image F.copyLink
  route := F.pairRoute R.toRequestRouting
  supported := F.pairRoute_supported R.toRequestRouting
  buying_bound := by
    have h := Finset.sum_image_le_of_nonneg (f := F.bottleneck price) (s := R.selected)
      (g := F.copyLink) (fun e _ => walkBottleneck_nonneg _ _)
    exact h.trans R.buying_bound
  length_bound := by
    intro t x y
    rw [F.pairRoute_cost]
    have h := R.length_bound (Fintype.equivFin F.Link ⟨t,x,y⟩)
    let e : F.Link := ⟨t,x,y⟩
    let i := Fintype.equivFin F.Link e
    change cost (length ∘ F.copyLink) (R.route i) +
      allowance (F.source (F.pairAt i)) + allowance (F.target (F.pairAt i)) ≤
        generalPathStretch gamma (Fintype.card C)*F.label (F.pairAt i).1 at h
    have hi : F.pairAt i = e := (Fintype.equivFin F.Link).symm_apply_apply e
    rw [hi] at h
    exact h

theorem all_pairs_general_spanner_exists
    (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6*F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (gamma : ℝ) (hgamma : 1 < gamma) :
    Nonempty (F.AllPairsSpannerCertificate price allowance length gamma (generalPathStretch gamma (Fintype.card C))) := by
  obtain ⟨R⟩ := F.allPairsFamily.general_spanner_exists price allowance (length ∘ F.copyLink) hp
    (fun t => hlabel (F.pairAt t).1)
    (fun s t h => hspacing (F.pairAt s).1 (F.pairAt t).1 h)
    (fun t x => hallow (F.pairAt t).1 x)
    (fun e => hlink (F.copyLink e)) gamma hgamma F.copyLeft F.copyRight
  exact ⟨F.allPairsOfGeneralCopyCertificate price allowance length gamma R⟩

#print axioms all_pairs_general_spanner_exists

end TreeFamily
end BuyAtBulkTight.Spanner
