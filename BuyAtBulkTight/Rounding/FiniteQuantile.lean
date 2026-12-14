import BuyAtBulkTight.Packing.FractionalPrefixes
import Mathlib.Data.Finset.Max

/-!
# Quantile retention for a finite path distribution

The cutoff is chosen from the actual finite set of path lengths.  Its
lower-tail and upper-tail mass properties are proved from this choice.
The cheapest retained path and the length bound are then derived from
the original weighted means.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open scoped BigOperators

variable {P : Type*}

def cumulativeMass (paths : Finset P) (flow length : P → ℝ) (cutoff : ℝ) : ℝ :=
  ∑ p ∈ paths.filter (fun p => length p ≤ cutoff), flow p

def strictMass (paths : Finset P) (flow length : P → ℝ) (cutoff : ℝ) : ℝ :=
  ∑ p ∈ paths.filter (fun p => length p < cutoff), flow p

def retainedPaths (paths : Finset P) (flow length : P → ℝ) (cutoff : ℝ) : Finset P :=
  paths.filter fun p => 0 < flow p ∧ length p ≤ cutoff

/-- A finite quantile is attained by one of the path lengths and has the
usual left and right cumulative-mass inequalities. -/
structure IsFiniteQuantile (paths : Finset P) (flow length : P → ℝ)
    (ρ cutoff : ℝ) : Prop where
  attained : ∃ p ∈ paths, length p = cutoff
  mass_ge : ρ ≤ cumulativeMass paths flow length cutoff
  mass_lt : strictMass paths flow length cutoff < ρ

theorem exists_finiteQuantile (paths : Finset P) (flow length : P → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hunit : ∑ p ∈ paths, flow p = 1) :
    ∃ cutoff, IsFiniteQuantile paths flow length ρ cutoff := by
  classical
  have hne : paths.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hunit
    norm_num at hunit
  let candidates := paths.filter fun p => ρ ≤ cumulativeMass paths flow length (length p)
  have hcne : candidates.Nonempty := by
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image paths length hne
    have hfilter : paths.filter (fun p => length p ≤ length q) = paths := by
      exact Finset.filter_eq_self.mpr hmax
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
    simpa [cumulativeMass, hfilter, hunit] using hρ1
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image candidates length hcne
  refine ⟨length q, ⟨⟨q, (Finset.mem_filter.mp hq).1, rfl⟩,
    (Finset.mem_filter.mp hq).2, ?_⟩⟩
  let lower := paths.filter fun p => length p < length q
  by_cases hlo : lower.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image lower length hlo
    have hps := (Finset.mem_filter.mp hp).1
    have hpq := (Finset.mem_filter.mp hp).2
    have hfilter : paths.filter (fun r => length r ≤ length p) = lower := by
      ext r
      change r ∈ paths.filter (fun r => length r ≤ length p) ↔
        r ∈ paths.filter (fun r => length r < length q)
      simp only [Finset.mem_filter]
      constructor
      · intro hr
        exact ⟨hr.1, hr.2.trans_lt hpq⟩
      · intro hr
        exact ⟨hr.1, hmax r (Finset.mem_filter.mpr hr)⟩
    by_contra hnot
    have hmass : ρ ≤ cumulativeMass paths flow length (length p) := by
      simpa [cumulativeMass, hfilter, strictMass, lower] using le_of_not_gt hnot
    exact (not_le_of_gt hpq) (hmin p (Finset.mem_filter.mpr ⟨hps, hmass⟩))
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hlo
    change (∑ p ∈ lower, flow p) < ρ
    simpa [hempty] using hρ

theorem retained_mass_eq (paths : Finset P) (flow length : P → ℝ) (cutoff : ℝ)
    (hf : ∀ p, 0 ≤ flow p) :
    (∑ p ∈ retainedPaths paths flow length cutoff, flow p) =
      cumulativeMass paths flow length cutoff := by
  classical
  simp only [retainedPaths, cumulativeMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hpos : 0 < flow p
  · simp [hpos]
  · have hz : flow p = 0 := le_antisymm (le_of_not_gt hpos) (hf p)
    simp [hz]

theorem finiteQuantile_nonneg (paths : Finset P) (flow length : P → ℝ) {ρ cutoff : ℝ}
    (hl : ∀ p, 0 ≤ length p) (hq : IsFiniteQuantile paths flow length ρ cutoff) :
    0 ≤ cutoff := by
  obtain ⟨p, _, rfl⟩ := hq.attained
  exact hl p

/-- The first-moment bound follows from the mass at or above the cutoff,
including any atom at the cutoff. -/
theorem finiteQuantile_mean_bound (paths : Finset P) (flow length : P → ℝ)
    {ρ cutoff : ℝ} (hf : ∀ p, 0 ≤ flow p) (hl : ∀ p, 0 ≤ length p)
    (hunit : ∑ p ∈ paths, flow p = 1)
    (hq : IsFiniteQuantile paths flow length ρ cutoff) :
    (1 - ρ) * cutoff ≤ ∑ p ∈ paths, flow p * length p := by
  classical
  let lower := paths.filter fun p => length p < cutoff
  let upper := paths.filter fun p => ¬ length p < cutoff
  have hsplit : (∑ p ∈ lower, flow p) + ∑ p ∈ upper, flow p = 1 := by
    rw [← hunit]
    exact Finset.sum_filter_add_sum_filter_not paths (fun p => length p < cutoff) flow
  have hmass : 1 - ρ ≤ ∑ p ∈ upper, flow p := by
    have hlo := hq.mass_lt
    change (∑ p ∈ lower, flow p) < ρ at hlo
    linarith
  have hc : 0 ≤ cutoff := finiteQuantile_nonneg paths flow length hl hq
  calc
    (1 - ρ) * cutoff ≤ (∑ p ∈ upper, flow p) * cutoff :=
      mul_le_mul_of_nonneg_right hmass hc
    _ = ∑ p ∈ upper, flow p * cutoff := Finset.sum_mul ..
    _ ≤ ∑ p ∈ upper, flow p * length p := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left
        (le_of_not_gt (Finset.mem_filter.mp hp).2) (hf p)
    _ ≤ ∑ p ∈ paths, flow p * length p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun p _ _ => mul_nonneg (hf p) (hl p))

theorem finiteQuantile_le_mean (paths : Finset P) (flow length : P → ℝ)
    {ρ cutoff : ℝ} (hf : ∀ p, 0 ≤ flow p) (hl : ∀ p, 0 ≤ length p)
    (hρ1 : ρ < 1) (hunit : ∑ p ∈ paths, flow p = 1)
    (hq : IsFiniteQuantile paths flow length ρ cutoff) :
    cutoff ≤ (∑ p ∈ paths, flow p * length p) / (1 - ρ) := by
  apply (le_div_iff₀ (sub_pos.mpr hρ1)).mpr
  simpa [mul_comm] using finiteQuantile_mean_bound paths flow length hf hl hunit hq

/-- Finite averaging produces a cheapest retained path within the
fractional buying budget divided by the retained mass. -/
theorem exists_cheapest_retained (paths : Finset P) (flow buying : P → ℝ)
    (ρ B : ℝ) (hf : ∀ p, 0 ≤ flow p) (hb : ∀ p, 0 ≤ buying p)
    (hρ : 0 < ρ) (hmass : ρ ≤ ∑ p ∈ paths, flow p)
    (hbudget : ∑ p ∈ paths, flow p * buying p ≤ B) :
    ∃ q ∈ paths, (∀ p ∈ paths, buying q ≤ buying p) ∧ buying q ≤ B / ρ := by
  classical
  have hne : paths.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hmass
    exact (not_le_of_gt hρ) hmass
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image paths buying hne
  refine ⟨q, hq, hmin, (le_div_iff₀ hρ).mpr ?_⟩
  calc
    buying q * ρ ≤ buying q * (∑ p ∈ paths, flow p) :=
      mul_le_mul_of_nonneg_left hmass (hb q)
    _ = ∑ p ∈ paths, flow p * buying q := by rw [Finset.mul_sum]; simp [mul_comm]
    _ ≤ ∑ p ∈ paths, flow p * buying p :=
      Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hmin p hp) (hf p))
    _ ≤ B := hbudget

/-- A quantile cutoff, its positive-flow retained set, and its cheapest
path are all obtained from one raw finite unit-flow distribution. -/
theorem exists_retained_quantile_closed (paths : Finset P) (flow length buying : P → ℝ)
    (ρ B : ℝ) (hf : ∀ p, 0 ≤ flow p)
    (hb : ∀ p, 0 ≤ buying p) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hunit : ∑ p ∈ paths, flow p = 1)
    (hbudget : ∑ p ∈ paths, flow p * buying p ≤ B) :
    ∃ cutoff q, IsFiniteQuantile paths flow length ρ cutoff ∧
      q ∈ retainedPaths paths flow length cutoff ∧
      (∀ p ∈ retainedPaths paths flow length cutoff, buying q ≤ buying p) ∧
      buying q ≤ B / ρ ∧
      ρ ≤ ∑ p ∈ retainedPaths paths flow length cutoff, flow p := by
  classical
  obtain ⟨cutoff, hq⟩ := exists_finiteQuantile paths flow length ρ hρ hρ1 hunit
  have hm : ρ ≤ ∑ p ∈ retainedPaths paths flow length cutoff, flow p := by
    rw [retained_mass_eq paths flow length cutoff hf]
    exact hq.mass_ge
  have hbudget' : (∑ p ∈ retainedPaths paths flow length cutoff, flow p * buying p) ≤ B := by
    apply le_trans _ hbudget
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => mul_nonneg (hf p) (hb p))
  obtain ⟨q, hret, hmin, hcost⟩ := exists_cheapest_retained
    (retainedPaths paths flow length cutoff) flow buying ρ B hf hb hρ hm hbudget'
  exact ⟨cutoff, q, hq, hret, hmin, hcost, hm⟩

theorem exists_retained_quantile (paths : Finset P) (flow length buying : P → ℝ)
    (ρ B : ℝ) (hf : ∀ p, 0 ≤ flow p) (hl : ∀ p, 0 ≤ length p)
    (hb : ∀ p, 0 ≤ buying p) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hunit : ∑ p ∈ paths, flow p = 1)
    (hbudget : ∑ p ∈ paths, flow p * buying p ≤ B) :
    ∃ cutoff q, IsFiniteQuantile paths flow length ρ cutoff ∧
      q ∈ retainedPaths paths flow length cutoff ∧
      (∀ p ∈ retainedPaths paths flow length cutoff, buying q ≤ buying p) ∧
      buying q ≤ B / ρ ∧
      cutoff ≤ (∑ p ∈ paths, flow p * length p) / (1 - ρ) ∧
      ρ ≤ ∑ p ∈ retainedPaths paths flow length cutoff, flow p := by
  obtain ⟨cutoff, q, hq, hret, hmin, hcost, hm⟩ := exists_retained_quantile_closed
    paths flow length buying ρ B hf hb hρ hρ1.le hunit hbudget
  exact ⟨cutoff, q, hq, hret, hmin, hcost,
    finiteQuantile_le_mean paths flow length hf hl hρ1 hunit hq, hm⟩

end BuyAtBulkTight.Rounding
