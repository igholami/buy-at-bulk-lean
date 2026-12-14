import BuyAtBulkTight.Rounding.RetainedInstance

/-! Zero fractional length forces every retained quantile to be zero,
including the closed endpoint `ρ = 1`. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators

theorem finiteQuantile_zero_mean {P : Type*} (paths : Finset P) (flow length : P → ℝ)
    {ρ cutoff : ℝ} (hf : ∀ p, 0 ≤ flow p) (hl : ∀ p, 0 ≤ length p)
    (hρ : ρ ≤ 1) (hunit : ∑ p ∈ paths, flow p = 1)
    (hq : IsFiniteQuantile paths flow length ρ cutoff)
    (hmean : ∑ p ∈ paths, flow p * length p = 0) : cutoff = 0 := by
  classical
  have hc := finiteQuantile_nonneg paths flow length hl hq
  apply le_antisymm _ hc
  by_contra hn
  have hpos : 0 < cutoff := lt_of_not_ge hn
  let lower := paths.filter fun p => length p < cutoff
  let upper := paths.filter fun p => ¬ length p < cutoff
  have hsplit : (∑ p ∈ lower, flow p) + ∑ p ∈ upper, flow p = 1 := by
    rw [← hunit]
    exact Finset.sum_filter_add_sum_filter_not paths (fun p => length p < cutoff) flow
  have hmass : 0 < ∑ p ∈ upper, flow p := by
    have hlo := hq.mass_lt
    change (∑ p ∈ lower, flow p) < ρ at hlo
    linarith
  have hcost : (∑ p ∈ upper, flow p) * cutoff ≤ ∑ p ∈ paths, flow p * length p := by
    calc
      (∑ p ∈ upper, flow p) * cutoff = ∑ p ∈ upper, flow p * cutoff := Finset.sum_mul ..
      _ ≤ ∑ p ∈ upper, flow p * length p := by
        apply Finset.sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_left (le_of_not_gt (Finset.mem_filter.mp hp).2) (hf p)
      _ ≤ ∑ p ∈ paths, flow p * length p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => mul_nonneg (hf p) (hl p))
  rw [hmean] at hcost
  exact (not_le_of_gt (mul_pos hmass hpos)) hcost

namespace RetainedRequest
variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : I → Type*} {lp : FinitePathLP G I P} {ρ : ℝ} {i : I}

theorem cutoff_zero (ret : RetainedRequest lp ρ i) (hρ : ρ ≤ 1)
    (hzero : lp.fractionalLength i = 0) : ret.cutoff = 0 :=
  finiteQuantile_zero_mean (lp.paths i) (lp.flow i) (lp.pathLength i)
    (lp.flow_nonneg i) (lp.pathLength_nonneg i) hρ (lp.unit i) ret.quantile hzero

end RetainedRequest
end BuyAtBulkTight.Rounding
