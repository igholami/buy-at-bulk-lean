import BuyAtBulkTight.Packing.CenterSelection
import BuyAtBulkTight.Rounding.NodeWalks

/-!
# Realizing the chronological center assignments

The center remains a row identity.  Its representative in the original
graph is supplied separately, so centers at different levels need not be
identified when their representatives agree.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Packing
open scoped BigOperators

variable {V R : Type*} {P : R → Type*} [DecidableEq V] {G : SimpleGraph V}

def rowMarks (paths : (r : R) → Finset (P r)) (terminal target : R → V)
    (path : (r : R) → P r → G.Walk (terminal r) (target r))
    (buying : V → ℝ) (τ : ℝ) (r : R) : Finset V :=
  marks (paths r) (fun p => (path r p).support) buying τ

theorem mem_rowMarks_iff (paths : (r : R) → Finset (P r)) (terminal target : R → V)
    (path : (r : R) → P r → G.Walk (terminal r) (target r))
    (buying : V → ℝ) (τ : ℝ) (r : R) (v : V) :
    v ∈ rowMarks paths terminal target path buying τ r ↔
      ∃ p ∈ paths r, v ∈ thresholdPrefix buying τ (path r p).support := by
  classical
  simp [rowMarks, marks]

/-- A covered overlap gives a concrete arm to an earlier selected center.
The length function is never changed when the meeting vertex is bought. -/
theorem exists_saved_arm (paths : (r : R) → Finset (P r)) (terminal target : R → V)
    (path : (r : R) → P r → G.Walk (terminal r) (target r))
    (buying length opening : V → ℝ) (allowance : R → ℝ) (τ δ : ℝ)
    (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hpath : ∀ r p, p ∈ paths r → walkCost length (path r p) ≤ allowance r)
    (rows : List R) (sorted : rows.Pairwise (fun r s => allowance r ≤ allowance s))
    (bought : Finset V) {q : R × Finset V}
    (hq : q ∈ savedOverlaps (rowMarks paths terminal target path buying τ)
      opening δ rows ∅)
    (covered : ∃ v ∈ bought, v ∈ q.2) :
    ∃ c ∈ selectCenters (rowMarks paths terminal target path buying τ) opening δ rows ∅,
      allowance c ≤ allowance q.1 ∧
      ∃ arm : G.Walk (terminal q.1) (terminal c),
        walkCost (residualPrice buying bought) arm ≤ 2 * τ ∧
        walkCost length arm ≤ allowance q.1 + allowance c := by
  classical
  obtain ⟨v, hvb, hvq⟩ := covered
  have hvr := savedOverlap_subset_marks (rowMarks paths terminal target path buying τ)
    opening δ rows ∅ hq hvq
  obtain ⟨p, hp, hpm⟩ := (mem_rowMarks_iff paths terminal target path buying τ q.1 v).mp hvr
  obtain hvoid | ⟨c, hc, hvc, hac⟩ := savedOverlap_owner
    (rowMarks paths terminal target path buying τ) opening δ allowance rows sorted ∅ hq hvq
  · simp at hvoid
  · obtain ⟨p', hp', hcm⟩ := (mem_rowMarks_iff paths terminal target path buying τ c v).mp hvc
    refine ⟨c, hc, hac, markedArm buying τ (path q.1 p) (path c p') hpm hcm, ?_, ?_⟩
    · exact markedArm_buying_le buying (residualPrice buying bought) τ
        (residualPrice_le buying bought hb) (residualPrice_nonneg buying bought hb)
        (path q.1 p) (path c p') (residualPrice_of_bought buying hvb) hpm hcm
    · exact (markedArm_length_le buying length τ hl (path q.1 p) (path c p') hpm hcm).trans
        (add_le_add (hpath q.1 p hp) (hpath c p' hp'))

/-- Every processed endpoint is assigned to an actual selected center,
with a concrete arm satisfying both bounds. -/
theorem exists_center_arm (paths : (r : R) → Finset (P r)) (terminal target : R → V)
    (path : (r : R) → P r → G.Walk (terminal r) (target r))
    (buying length opening : V → ℝ) (allowance : R → ℝ) (τ δ : ℝ)
    (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ r, 0 ≤ allowance r) (hτ : 0 ≤ τ)
    (hfreeb : ∀ r, buying (terminal r) = 0)
    (hfreel : ∀ r, length (terminal r) = 0)
    (hpath : ∀ r p, p ∈ paths r → walkCost length (path r p) ≤ allowance r)
    (rows : List R) (sorted : rows.Pairwise (fun r s => allowance r ≤ allowance s))
    (bought : Finset V)
    (covered : ∀ q ∈ savedOverlaps (rowMarks paths terminal target path buying τ)
      opening δ rows ∅, ∃ v ∈ bought, v ∈ q.2)
    {r : R} (hr : r ∈ rows) :
    ∃ c ∈ selectCenters (rowMarks paths terminal target path buying τ) opening δ rows ∅,
      allowance c ≤ allowance r ∧
      ∃ arm : G.Walk (terminal r) (terminal c),
        walkCost (residualPrice buying bought) arm ≤ 2 * τ ∧
        walkCost length arm ≤ allowance r + allowance c ∧
        walkCost length arm ≤ 2 * allowance r := by
  rcases row_center_or_saved (rowMarks paths terminal target path buying τ)
    opening δ rows ∅ hr with hc | ⟨A, hA⟩
  · refine ⟨r, hc, le_rfl, SimpleGraph.Walk.nil, ?_, ?_, ?_⟩
    · rw [walkCost_nil]
      have hres := residualPrice_le buying bought hb (terminal r)
      rw [hfreeb r] at hres
      linarith
    · simp only [walkCost_nil, hfreel r]
      linarith [hu r]
    · simp only [walkCost_nil, hfreel r]
      linarith [hu r]
  · obtain ⟨c, hc, huc, arm, hbarm, hlarm⟩ := exists_saved_arm paths terminal target path
      buying length opening allowance τ δ hb hl hpath rows sorted bought hA (covered _ hA)
    refine ⟨c, hc, huc, arm, hbarm, hlarm, ?_⟩
    change walkCost length arm ≤ allowance r + allowance c at hlarm
    change allowance c ≤ allowance r at huc
    linarith

end BuyAtBulkTight.Rounding
