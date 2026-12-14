import BuyAtBulkTight.Rounding.FinitePartition

/-! Finite first-moment averaging of quantile cutoffs. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators
variable {P : Type*}

theorem cumulative_sub_strict (paths : Finset P) (flow length : P → ℝ) (q : ℝ) :
    cumulativeMass paths flow length q - strictMass paths flow length q =
      ∑ p ∈ paths.filter (fun p => length p = q), flow p := by
  classical
  simp only [cumulativeMass, strictMass, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_trichotomy (length p) q with hlt | heq | hgt
  · simp [hlt, hlt.le, ne_of_lt hlt]
  · simp [heq]
  · simp [not_le_of_gt hgt, not_lt_of_ge hgt.le, ne_of_gt hgt]

theorem strict_le_cumulative (paths : Finset P) (flow length : P → ℝ) (q : ℝ)
    (hf : ∀ p, 0 ≤ flow p) : strictMass paths flow length q ≤ cumulativeMass paths flow length q := by
  have hz : 0 ≤ cumulativeMass paths flow length q - strictMass paths flow length q := by
    rw [cumulative_sub_strict]
    exact Finset.sum_nonneg (fun p _ => hf p)
  linarith

theorem atom_weighted_mean (paths : Finset P) (flow length : P → ℝ) :
    (∑ q ∈ paths.image length, q *
      (cumulativeMass paths flow length q - strictMass paths flow length q)) =
      ∑ p ∈ paths, flow p * length p := by
  classical
  simp only [cumulative_sub_strict, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single (length p)]
  · simp [mul_comm]
  · intro q _ hq
    simp [Ne.symm hq]
  · intro hn
    exact False.elim (hn (Finset.mem_image.mpr ⟨p, hp, rfl⟩))

/-- A partition containing all strict cumulative masses charges each
quantile atom by at most its original probability mass. -/
theorem quantile_partition_mean {a : ℝ} (T : FinitePartition a 1)
    (paths : Finset P) (flow length : P → ℝ)
    (hf : ∀ p, 0 ≤ flow p) (hl : ∀ p, 0 ≤ length p)
    (cutoff : Fin T.count → ℝ)
    (hq : ∀ j, IsFiniteQuantile paths flow length (T.right j) (cutoff j))
    (hno : ∀ p ∈ paths, ∀ j : Fin T.count,
      ¬ (T.left j < strictMass paths flow length (length p) ∧
          strictMass paths flow length (length p) < T.right j)) :
    (∑ j, T.width j * cutoff j) ≤ ∑ p ∈ paths, flow p * length p := by
  classical
  let Q := paths.image length
  have hmem (j : Fin T.count) : cutoff j ∈ Q := by
    obtain ⟨p, hp, heq⟩ := (hq j).attained
    exact Finset.mem_image.mpr ⟨p, hp, heq⟩
  have hwidth (q : ℝ) :
      (∑ j ∈ Finset.univ.filter (fun j => cutoff j = q), T.width j) ≤
        cumulativeMass paths flow length q - strictMass paths flow length q := by
    apply T.selected_width_le _ _ _ (strict_le_cumulative paths flow length q hf)
    intro j hj
    have hjq := (Finset.mem_filter.mp hj).2
    constructor
    · obtain ⟨p, hp, hpq⟩ := (hq j).attained
      by_contra hn
      have hlt : T.left j < strictMass paths flow length q := lt_of_not_ge hn
      apply hno p hp j
      rw [hpq, hjq]
      exact ⟨hlt, by simpa only [hjq] using (hq j).mass_lt⟩
    · simpa only [hjq] using (hq j).mass_ge
  calc
    (∑ j, T.width j * cutoff j) =
        ∑ q ∈ Q, q * (∑ j ∈ Finset.univ.filter (fun j => cutoff j = q), T.width j) := by
      simp only [Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (cutoff j)]
      · simp [mul_comm]
      · intro q _ hq'
        simp [Ne.symm hq']
      · intro hn
        exact False.elim (hn (hmem j))
    _ ≤ ∑ q ∈ Q, q * (cumulativeMass paths flow length q - strictMass paths flow length q) := by
      apply Finset.sum_le_sum
      intro q hq'
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq'
      exact mul_le_mul_of_nonneg_left (hwidth _) (hl p)
    _ = _ := atom_weighted_mean paths flow length

end BuyAtBulkTight.Rounding
