import BuyAtBulkTight.Tariff.Thresholds
import BuyAtBulkTight.Tariff.Grid

/-! The explicit query set has at most `h * (c+1)` positive loads. -/
noncomputable section
namespace BuyAtBulkTight.Tariff.OrderedDemands
open scoped BigOperators

variable {h : ℕ} (d : OrderedDemands h)

def queryPoint (c : ℕ) (p : Fin h × Fin (c + 1)) : ℝ :=
  gridPoint (d.lower p.1.val) (d.upper p.1.val) c p.2.val

def querySet (c : ℕ) : Finset ℝ := Finset.univ.image (d.queryPoint c)

theorem querySet_card (c : ℕ) : (d.querySet c).card ≤ h * (c + 1) := by
  exact (Finset.card_image_le).trans_eq (by simp)

theorem queryPoint_pos (c : ℕ) (p : Fin h × Fin (c + 1)) : 0 < d.queryPoint c p :=
  (d.lower_pos p.1.isLt).trans_le (gridPoint_ge_lower (d.lower_le_upper p.1.isLt))

theorem queryPoint_le_total {c : ℕ} (hc : 0 < c) (p : Fin h × Fin (c + 1)) :
    d.queryPoint c p ≤ demandPrefix d.value h := by
  have bound := gridPoint_le_upper (d.lower_le_upper p.1.isLt) hc (Nat.le_of_lt_succ p.2.isLt)
  refine bound.trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt p.1.isLt))
    (fun i hi _ => (d.positive i (Finset.mem_range.mp hi)).le)

theorem querySet_pos {c : ℕ} {t : ℝ} (ht : t ∈ d.querySet c) : 0 < t := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
  exact d.queryPoint_pos c p

theorem querySet_le_total {c : ℕ} (hc : 0 < c) {t : ℝ} (ht : t ∈ d.querySet c) :
    t ≤ demandPrefix d.value h := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
  exact d.queryPoint_le_total hc p

theorem total_mem_querySet {c : ℕ} (hc : 0 < c) (hh : 0 < h) :
    demandPrefix d.value h ∈ d.querySet c := by
  let last : Fin h := ⟨h - 1, by omega⟩
  refine Finset.mem_image.mpr ⟨(last, ⟨c, by omega⟩), Finset.mem_univ _, ?_⟩
  unfold queryPoint
  rw [gridPoint_last _ _ hc]
  have step : h - 1 + 1 = h := by omega
  simp [last, upper, step]

/-- The number of queries is linear in the number of requests for fixed
`c`, and every positive subset load has a queried predecessor at the
claimed multiplicative distance. -/
theorem querySet_covers {c : ℕ} (hc : 0 < c) (S : Finset ℕ) (hS : S ⊆ Finset.range h)
    (hpositive : 0 < ∑ i ∈ S, d.value i) :
    ∃ t ∈ d.querySet c, 0 < t ∧ t ≤ ∑ i ∈ S, d.value i ∧
      (∑ i ∈ S, d.value i) ≤ (1 + 1 / (c : ℝ)) * t := by
  obtain ⟨j, jh, low, up⟩ := d.positive_subset_covered S hS hpositive
  obtain ⟨k, below, near⟩ := grid_covers hc (d.lower_pos jh) (d.lower_le_upper jh)
    (d.upper_le_twice_lower j) low up
  let p : Fin h × Fin (c + 1) := (⟨j,jh⟩,k)
  refine ⟨d.queryPoint c p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩,
    d.queryPoint_pos c p, below, near⟩

end BuyAtBulkTight.Tariff.OrderedDemands
