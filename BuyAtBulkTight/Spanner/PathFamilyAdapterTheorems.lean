import BuyAtBulkTight.Spanner.PathFamilyAdapter
import BuyAtBulkTight.Spanner.AllPairsFamily
import BuyAtBulkTight.Spanner.WeightedSpanner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Standalone sharp spanners for price-unimodal path families

These theorems start with the manuscript's local input data: actual indexed
paths, strict increase to the equal middle prices, original and rounded
labels, and the two link-length estimates. The strict-bottleneck geometry is
proved in `PathFamilyAdapter`, and the existing finite spanner construction
then supplies the selected links and supported walks. Link buying prices may
be any nonnegative amounts below their actual tree bottlenecks.

This file asserts mathematical existence and bounds. It does not assert a
machine-time bound for an executable implementation.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators

namespace IndexedPathFamily

variable {C : Type} [Fintype C] [DecidableEq C]
  (F : IndexedPathFamily C) (rounded : Fin F.count → ℝ)
  (price allowance : C → ℝ) (length : (F.toTreeFamily rounded).Link → ℝ)
  (hr : F.RoundedLabels rounded)
  (hg : F.LocalGeometry rounded price allowance length)

include hr hg

/-- The all-pairs sharp certificate follows from the path-family hypotheses,
including successive (rather than already pairwise) label separation. -/
theorem all_pairs_certificate (gamma : ℝ) (hgamma : 1 < gamma) :
    Nonempty ((F.toTreeFamily rounded).AllPairsSpannerCertificate
      price allowance length gamma (TreeFamily.pathStretch gamma (Fintype.card C))) := by
  apply (F.toTreeFamily rounded).all_pairs_path_spanner_exists
    price allowance length hg.price_nonneg
    (fun t => hr.nonneg t) (fun s t h => hr.spacing s t h)
    (fun t x => hg.rounded_allowance hr t x)
    (fun e => hg.rounded_length hr e)
    (fun e hs => hg.rounded_short_length hr e hs) gamma hgamma

/-- The weighted certificate is constructed from exactly the same local
path-family geometry, for arbitrary designated occurrence pairs and weights. -/
theorem weighted_certificate (gamma : ℝ) (hgamma : 1 < gamma)
    (left right : (t : Fin F.count) → F.Position t)
    (weight : Fin F.count → ℝ) (hw : ∀ t, 0 ≤ weight t) :
    Nonempty ((F.toTreeFamily rounded).WeightedPathSpannerCertificate
      price allowance length gamma left right weight) := by
  apply (F.toTreeFamily rounded).weighted_spanner_exists
    price allowance length hg.price_nonneg
    (fun t => hr.nonneg t) (fun s t h => hr.spacing s t h)
    (fun t x => hg.rounded_allowance hr t x)
    (fun e => hg.rounded_length hr e)
    (fun e hs => hg.rounded_short_length hr e hs) gamma hgamma left right weight hw

/-- A common selected set works for every pair of occurrences of every path.
The conclusion charges the supplied link prices, not the possibly larger
bottleneck upper bounds used to run the construction. -/
theorem all_pairs_spanner_exists
    (buying : (F.toTreeFamily rounded).Link → ℝ)
    (hbuy : ∀ e, buying e ≤ (F.toTreeFamily rounded).bottleneck price e)
    (gamma : ℝ) (hgamma : 1 < gamma) :
    ∃ (R : (F.toTreeFamily rounded).AllPairsSpannerCertificate
        price allowance length gamma (TreeFamily.pathStretch gamma (Fintype.card C))),
      (∑ e ∈ R.selected, buying e) ≤ (1 + 2 * gamma) * ∑ c, price c := by
  obtain ⟨R⟩ := F.all_pairs_certificate rounded price allowance length hr hg gamma hgamma
  refine ⟨R, ?_⟩
  exact (Finset.sum_le_sum (fun e _ => hbuy e)).trans R.buying_bound

/-- The weighted path-family theorem with its factor outside the weighted
label sum, the actual supplied buying charges, and preservation of zero
original labels. All selected-link walks and support proofs are returned. -/
theorem weighted_spanner_exists
    (buying : (F.toTreeFamily rounded).Link → ℝ)
    (hbuy : ∀ e, buying e ≤ (F.toTreeFamily rounded).bottleneck price e)
    (gamma : ℝ) (hgamma : 1 < gamma)
    (left right : (t : Fin F.count) → F.Position t)
    (weight : Fin F.count → ℝ) (hw : ∀ t, 0 ≤ weight t) :
    ∃ R : (F.toTreeFamily rounded).RequestRouting left right,
      (∑ e ∈ R.selected, buying e) ≤ (1 + 2 * gamma) * ∑ c, price c ∧
      (∑ t, weight t * R.augmentedLength length allowance t) ≤
        TreeFamily.weightedPathStretch gamma (Fintype.card C) *
          ∑ t, weight t * rounded t ∧
      ∀ t, F.label t = 0 → R.augmentedLength length allowance t ≤ 0 := by
  obtain ⟨R⟩ := F.weighted_certificate rounded price allowance length hr hg
    gamma hgamma left right weight hw
  refine ⟨R.toRequestRouting, ?_, ?_, ?_⟩
  · exact (Finset.sum_le_sum (fun e _ => hbuy e)).trans R.buying_bound
  · calc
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
    exact R.zero_length t (hr.zero t ht)

#print axioms all_pairs_certificate
#print axioms weighted_certificate
#print axioms all_pairs_spanner_exists
#print axioms weighted_spanner_exists

end IndexedPathFamily
end BuyAtBulkTight.Spanner
