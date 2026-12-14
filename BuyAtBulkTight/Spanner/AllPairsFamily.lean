import BuyAtBulkTight.Spanner.PathSpanner
import BuyAtBulkTight.Spanner.MapLinks

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
open SelectedLinkWalk
namespace TreeFamily
variable {C : Type} (F : TreeFamily C)

noncomputable def pairAt (i : Fin (Fintype.card F.Link)) : F.Link :=
  (Fintype.equivFin F.Link).symm i

/-- One copy for every ordered occurrence pair. The priced point set is
unchanged, so this reduction does not inflate the buying potential or N. -/
noncomputable def allPairsFamily : TreeFamily C where
  count := Fintype.card F.Link
  occCount i := F.occCount (F.pairAt i).1
  graph i := F.graph (F.pairAt i).1
  isTree i := F.isTree (F.pairAt i).1
  occurrence i := F.occurrence (F.pairAt i).1
  label i := F.label (F.pairAt i).1

noncomputable def copyLeft (i : Fin F.allPairsFamily.count) : Fin (F.allPairsFamily.occCount i) :=
  (F.pairAt i).2.1

noncomputable def copyRight (i : Fin F.allPairsFamily.count) : Fin (F.allPairsFamily.occCount i) :=
  (F.pairAt i).2.2

noncomputable def copyLink (e : F.allPairsFamily.Link) : F.Link :=
  ⟨(F.pairAt e.1).1,e.2⟩

@[simp] theorem copyLink_source (e : F.allPairsFamily.Link) :
    F.source (F.copyLink e) = F.allPairsFamily.source e := rfl

@[simp] theorem copyLink_target (e : F.allPairsFamily.Link) :
    F.target (F.copyLink e) = F.allPairsFamily.target e := rfl

@[simp] theorem copyLink_bottleneck (price : C → ℝ) (e : F.allPairsFamily.Link) :
    F.bottleneck price (F.copyLink e) = F.allPairsFamily.bottleneck price e := rfl

noncomputable def pairRoute (R : F.allPairsFamily.RequestRouting F.copyLeft F.copyRight)
    (t : Fin F.count) (x y : Fin (F.occCount t)) :
    SelectedLinkWalk F.pointLinks (F.occurrence t x) (F.occurrence t y) :=
  let e : F.Link := ⟨t,x,y⟩
  let i := Fintype.equivFin F.Link e
  let h : F.pairAt i = e := (Fintype.equivFin F.Link).symm_apply_apply e
  ((R.route i).mapLinks F.copyLink (fun _ => rfl) (fun _ => rfl)).cast
    (congrArg F.source h) (congrArg F.target h)

theorem pairRoute_supported (R : F.allPairsFamily.RequestRouting F.copyLeft F.copyRight)
    (t : Fin F.count) (x y : Fin (F.occCount t)) :
    (F.pairRoute R t x y).UsesOnly (R.selected.image F.copyLink) := by
  intro e he
  dsimp only [pairRoute] at he
  erw [used_cast] at he
  exact usesOnly_mapLinks F.copyLink (fun _ => rfl) (fun _ => rfl)
    (R.supported (Fintype.equivFin F.Link ⟨t,x,y⟩)) e he

theorem pairRoute_cost (R : F.allPairsFamily.RequestRouting F.copyLeft F.copyRight)
    (length : F.Link → ℝ) (t : Fin F.count) (x y : Fin (F.occCount t)) :
    cost length (F.pairRoute R t x y) =
      cost (length ∘ F.copyLink) (R.route (Fintype.equivFin F.Link ⟨t,x,y⟩)) := by
  dsimp only [pairRoute]
  erw [cost_cast,cost_mapLinks]
  rfl

structure AllPairsSpannerCertificate [Fintype C]
    (price allowance : C → ℝ) (length : F.Link → ℝ) (gamma factor : ℝ) where
  selected : Finset F.Link
  route : ∀ t, (x y : Fin (F.occCount t)) →
    SelectedLinkWalk F.pointLinks (F.occurrence t x) (F.occurrence t y)
  supported : ∀ t x y, (route t x y).UsesOnly selected
  buying_bound : (∑ e ∈ selected, F.bottleneck price e) ≤ (1+2*gamma)*∑ c, price c
  length_bound : ∀ t x y, cost length (route t x y) +
    allowance (F.occurrence t x) + allowance (F.occurrence t y) ≤ factor*F.label t

noncomputable def allPairsOfCopyCertificate [Fintype C]
    (price allowance : C → ℝ) (length : F.Link → ℝ) (gamma : ℝ)
    (R : F.allPairsFamily.PathSpannerCertificate price allowance (length ∘ F.copyLink)
      gamma F.copyLeft F.copyRight) :
    F.AllPairsSpannerCertificate price allowance length gamma (pathStretch gamma (Fintype.card C)) where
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
        pathStretch gamma (Fintype.card C)*F.label (F.pairAt i).1 at h
    have hi : F.pairAt i = e := (Fintype.equivFin F.Link).symm_apply_apply e
    rw [hi] at h
    exact h

theorem all_pairs_path_spanner_exists [Fintype C] [DecidableEq C]
    (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6*F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (hshort : ∀ e : F.Link,
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) →
      length e ≤ 2*F.label e.1 + allowance (F.source e) + allowance (F.target e))
    (gamma : ℝ) (hgamma : 1 < gamma) :
    Nonempty (F.AllPairsSpannerCertificate price allowance length gamma (pathStretch gamma (Fintype.card C))) := by
  obtain ⟨R⟩ := F.allPairsFamily.path_spanner_exists price allowance (length ∘ F.copyLink) hp
    (fun t => hlabel (F.pairAt t).1)
    (fun s t h => hspacing (F.pairAt s).1 (F.pairAt t).1 h)
    (fun t x => hallow (F.pairAt t).1 x)
    (fun e => hlink (F.copyLink e))
    (fun e h => hshort (F.copyLink e) h)
    gamma hgamma F.copyLeft F.copyRight
  exact ⟨F.allPairsOfCopyCertificate price allowance length gamma R⟩

#print axioms all_pairs_path_spanner_exists

end TreeFamily
end BuyAtBulkTight.Spanner
