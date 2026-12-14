import BuyAtBulkTight.Spanner.PathFamilyAdapterTheorems
import BuyAtBulkTight.Spanner.PathFamilyAdapterLoops

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Available links only between distinct represented points

The paper does not require a link between two occurrences of one point.
We complete those pairs by empty passages, run the proved construction,
and explicitly erase every such step and selected loop afterward. The final
routes use only the supplied links and their original lengths and charges.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators

namespace IndexedPathFamily

variable {C : Type} [DecidableEq C] (F : IndexedPathFamily C)

/-- Only distinct represented endpoints require an available link. -/
structure AvailableGeometry (rounded : Fin F.count → ℝ)
    (price allowance : C → ℝ)
    (length : (F.toTreeFamily rounded).Link → ℝ) : Prop where
  price_nonneg : ∀ c, 0 ≤ price c
  unimodal : F.UnimodalPrices price
  allowance_nonneg : ∀ c, 0 ≤ allowance c
  allowance_le : ∀ t x, allowance (F.occurrence t x) ≤ F.label t
  length_nonneg : ∀ e, (F.toTreeFamily rounded).source e ≠
    (F.toTreeFamily rounded).target e → 0 ≤ length e
  length_le : ∀ e, (F.toTreeFamily rounded).source e ≠
    (F.toTreeFamily rounded).target e → length e ≤
      allowance ((F.toTreeFamily rounded).source e) + 3 * F.label e.1 +
        allowance ((F.toTreeFamily rounded).target e)
  same_side_length_le : ∀ e, (F.toTreeFamily rounded).source e ≠
    (F.toTreeFamily rounded).target e → F.SameSide e.1 e.2.1 e.2.2 →
      length e ≤ allowance ((F.toTreeFamily rounded).source e) +
        2 * F.label e.1 + allowance ((F.toTreeFamily rounded).target e)

theorem AvailableGeometry.complete {F : IndexedPathFamily C}
    {rounded : Fin F.count → ℝ} {price allowance : C → ℝ}
    {length : (F.toTreeFamily rounded).Link → ℝ}
    (hg : F.AvailableGeometry rounded price allowance length)
    (hr : F.RoundedLabels rounded) :
    F.LocalGeometry rounded price allowance
      ((F.toTreeFamily rounded).pointLinks.withoutLoopCost length) := by
  refine ⟨hg.price_nonneg, hg.unimodal, hg.allowance_nonneg, hg.allowance_le,
    ?_, ?_, ?_⟩
  · intro e
    change 0 ≤ if (F.toTreeFamily rounded).source e =
      (F.toTreeFamily rounded).target e then 0 else length e
    split_ifs with he
    · exact le_rfl
    · exact hg.length_nonneg e he
  · intro e
    change (if (F.toTreeFamily rounded).source e =
      (F.toTreeFamily rounded).target e then 0 else length e) ≤ _
    split_ifs with he
    · have hs := hg.allowance_nonneg ((F.toTreeFamily rounded).source e)
      have ht := hg.allowance_nonneg ((F.toTreeFamily rounded).target e)
      have hl := hr.label_nonneg e.1
      linarith
    · exact hg.length_le e he
  · intro e hside
    change (if (F.toTreeFamily rounded).source e =
      (F.toTreeFamily rounded).target e then 0 else length e) ≤ _
    split_ifs with he
    · have hs := hg.allowance_nonneg ((F.toTreeFamily rounded).source e)
      have ht := hg.allowance_nonneg ((F.toTreeFamily rounded).target e)
      have hl := hr.label_nonneg e.1
      linarith
    · exact hg.same_side_length_le e he hside

end IndexedPathFamily

namespace TreeFamily

variable {C : Type} [Fintype C] [DecidableEq C] (F : TreeFamily C)

/-- Erasure changes no route cost when empty passages were charged zero. -/
noncomputable def AllPairsSpannerCertificate.eraseLoops
    {price allowance : C → ℝ} {length : F.Link → ℝ} {gamma factor : ℝ}
    (R : F.AllPairsSpannerCertificate price allowance
      (F.pointLinks.withoutLoopCost length) gamma factor) :
    F.AllPairsSpannerCertificate price allowance length gamma factor where
  selected := F.pointLinks.withoutLoops R.selected
  route t x y := (R.route t x y).eraseLoops
  supported t x y := (R.route t x y).eraseLoops_supported R.selected (R.supported t x y)
  buying_bound := by
    rw [F.pointLinks.sum_withoutLoops]
    apply (Finset.sum_le_sum ?_).trans R.buying_bound
    intro e _
    unfold LinkSystem.withoutLoopCost
    split_ifs
    · exact walkBottleneck_nonneg _ _
    · exact le_rfl
  length_bound t x y := by
    rw [SelectedLinkWalk.cost_eraseLoops]
    exact R.length_bound t x y

noncomputable def RequestRouting.eraseLoops
    {left right : (t : Fin F.count) → Fin (F.occCount t)}
    (R : F.RequestRouting left right) : F.RequestRouting left right where
  selected := F.pointLinks.withoutLoops R.selected
  route t := (R.route t).eraseLoops
  supported t := (R.route t).eraseLoops_supported R.selected (R.supported t)

omit [Fintype C] in
theorem RequestRouting.eraseLoops_augmentedLength
    {left right : (t : Fin F.count) → Fin (F.occCount t)}
    (R : F.RequestRouting left right) (length : F.Link → ℝ)
    (allowance : C → ℝ) (t : Fin F.count) :
    (R.eraseLoops F).augmentedLength length allowance t =
      R.augmentedLength (F.pointLinks.withoutLoopCost length) allowance t := by
  unfold augmentedLength eraseLoops
  rw [SelectedLinkWalk.cost_eraseLoops]

end TreeFamily

namespace IndexedPathFamily

variable {C : Type} [Fintype C] [DecidableEq C]
  (F : IndexedPathFamily C) (rounded : Fin F.count → ℝ)
  (price allowance : C → ℝ) (length buying : (F.toTreeFamily rounded).Link → ℝ)
  (hr : F.RoundedLabels rounded)
  (hg : F.AvailableGeometry rounded price allowance length)
  (hbuy : ∀ e, (F.toTreeFamily rounded).source e ≠
    (F.toTreeFamily rounded).target e →
      buying e ≤ (F.toTreeFamily rounded).bottleneck price e)

include hr hg hbuy

/-- The manuscript's all-pairs path-family theorem, requiring available
links only between distinct points and returning no selected loops. -/
theorem available_all_pairs_spanner_exists (gamma : ℝ) (hgamma : 1 < gamma) :
    ∃ R : (F.toTreeFamily rounded).AllPairsSpannerCertificate
        price allowance length gamma (TreeFamily.pathStretch gamma (Fintype.card C)),
      (∀ e ∈ R.selected, (F.toTreeFamily rounded).source e ≠
        (F.toTreeFamily rounded).target e) ∧
      (∑ e ∈ R.selected, buying e) ≤ (1 + 2 * gamma) * ∑ c, price c := by
  obtain ⟨R⟩ := F.all_pairs_certificate rounded price allowance
    ((F.toTreeFamily rounded).pointLinks.withoutLoopCost length)
    hr (hg.complete hr) gamma hgamma
  let R' := R.eraseLoops (F.toTreeFamily rounded)
  have hno : ∀ e ∈ R'.selected, (F.toTreeFamily rounded).source e ≠
      (F.toTreeFamily rounded).target e := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  refine ⟨R', hno, ?_⟩
  exact (Finset.sum_le_sum (fun e he => hbuy e (hno e he))).trans R'.buying_bound

/-- The weighted path-family theorem with actual non-loop links, arbitrary
designated occurrence pairs, exact displayed factor, and zero-label routing. -/
theorem available_weighted_spanner_exists (gamma : ℝ) (hgamma : 1 < gamma)
    (left right : (t : Fin F.count) → F.Position t)
    (weight : Fin F.count → ℝ) (hw : ∀ t, 0 ≤ weight t) :
    ∃ R : (F.toTreeFamily rounded).RequestRouting left right,
      (∀ e ∈ R.selected, (F.toTreeFamily rounded).source e ≠
        (F.toTreeFamily rounded).target e) ∧
      (∑ e ∈ R.selected, buying e) ≤ (1 + 2 * gamma) * ∑ c, price c ∧
      (∑ t, weight t * R.augmentedLength length allowance t) ≤
        TreeFamily.weightedPathStretch gamma (Fintype.card C) *
          ∑ t, weight t * rounded t ∧
      ∀ t, F.label t = 0 → R.augmentedLength length allowance t ≤ 0 := by
  obtain ⟨R⟩ := F.weighted_certificate rounded price allowance
    ((F.toTreeFamily rounded).pointLinks.withoutLoopCost length)
    hr (hg.complete hr) gamma hgamma left right weight hw
  let R' := R.toRequestRouting.eraseLoops (F.toTreeFamily rounded)
  have hlength (t : Fin F.count) : R'.augmentedLength length allowance t =
      R.augmentedLength ((F.toTreeFamily rounded).pointLinks.withoutLoopCost length)
        allowance t :=
    R.toRequestRouting.eraseLoops_augmentedLength (F.toTreeFamily rounded) length allowance t
  refine ⟨R', ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · change (∑ e ∈ (F.toTreeFamily rounded).pointLinks.withoutLoops R.selected, buying e) ≤ _
    rw [(F.toTreeFamily rounded).pointLinks.sum_withoutLoops]
    apply (Finset.sum_le_sum ?_).trans R.buying_bound
    intro e _
    change (if (F.toTreeFamily rounded).source e =
      (F.toTreeFamily rounded).target e then 0 else buying e) ≤ _
    split_ifs with he
    · exact walkBottleneck_nonneg _ _
    · exact hbuy e he
  · calc
      _ = ∑ t, weight t * R.augmentedLength
          ((F.toTreeFamily rounded).pointLinks.withoutLoopCost length) allowance t := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hlength t]
      _ ≤ ∑ t, weight t *
          (TreeFamily.weightedPathStretch gamma (Fintype.card C) * rounded t) :=
        R.length_bound
      _ = TreeFamily.weightedPathStretch gamma (Fintype.card C) *
          ∑ t, weight t * rounded t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
  · intro t ht
    rw [hlength t]
    exact R.zero_length t (hr.zero t ht)

#print axioms available_all_pairs_spanner_exists
#print axioms available_weighted_spanner_exists

end IndexedPathFamily
end BuyAtBulkTight.Spanner
