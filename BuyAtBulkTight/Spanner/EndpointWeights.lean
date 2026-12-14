import BuyAtBulkTight.Spanner.Padding

set_option autoImplicit false

/-! Endpoint weights keep original request indices and multiplicities. -/
namespace BuyAtBulkTight.Spanner
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace EndpointWeights
variable {T K : Type*} [DecidableEq T] [Fintype K] [DecidableEq K]

def weight (requests : Finset T) (left right : T → K) (w : T → ℝ) (c : K) : ℝ :=
  ∑ t ∈ requests, ((if left t = c then w t else 0) + (if right t = c then w t else 0))

theorem nonneg (requests : Finset T) (left right : T → K) (w : T → ℝ)
    (hw : ∀ t ∈ requests, 0 ≤ w t) (c : K) : 0 ≤ weight requests left right w c := by
  apply Finset.sum_nonneg
  intro t ht
  exact add_nonneg (by split_ifs <;> simp_all) (by split_ifs <;> simp_all)

theorem weighted_sum (requests : Finset T) (left right : T → K) (w : T → ℝ) (cost : K → ℝ) :
    (∑ c : K, weight requests left right w c * cost c) =
      ∑ t ∈ requests, w t * (cost (left t) + cost (right t)) := by
  simp only [weight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq',mul_add]

theorem total (requests : Finset T) (left right : T → K) (w : T → ℝ) :
    (∑ c : K, weight requests left right w c) = 2 * ∑ t ∈ requests, w t := by
  have h := weighted_sum requests left right w (fun _ => 1)
  norm_num only [mul_one] at h
  simpa [Finset.sum_mul, mul_comm] using h

theorem zero_outside (requests : Finset T) (left right : T → K) (w : T → ℝ)
    (vertices : Finset K)
    (hl : ∀ t ∈ requests, left t ∈ vertices) (hr : ∀ t ∈ requests, right t ∈ vertices)
    (c : K) (hc : c ∉ vertices) : weight requests left right w c = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  have hleft : left t ≠ c := by intro he; exact hc (he ▸ hl t ht)
  have hright : right t ≠ c := by intro he; exact hc (he ▸ hr t ht)
  simp [hleft,hright]

theorem weighted_sum_on (requests : Finset T) (left right : T → K) (w : T → ℝ)
    (cost : K → ℝ) (vertices : Finset K)
    (hl : ∀ t ∈ requests, left t ∈ vertices) (hr : ∀ t ∈ requests, right t ∈ vertices) :
    (∑ c ∈ vertices, weight requests left right w c * cost c) =
      ∑ t ∈ requests, w t * (cost (left t) + cost (right t)) := by
  rw [← weighted_sum requests left right w cost]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c hc hn
  rw [zero_outside requests left right w vertices hl hr c hn,zero_mul]

end EndpointWeights
end
end BuyAtBulkTight.Spanner
