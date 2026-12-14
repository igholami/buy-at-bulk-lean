import BuyAtBulkTight.Rounding.CommonQuantilePartition
import BuyAtBulkTight.Rounding.ParameterArithmetic

/-!
# Deterministic finite selection of the retention parameter

The candidates are the right endpoints of the common quantile partition.
Their buying contribution is bounded by logarithmic telescoping, and their
rental contribution by the finite quantile-atom argument.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators

namespace FinitePartition
variable {a b : ℝ} (T : FinitePartition a b)

theorem count_pos (hab : a < b) : 0 < T.count := by
  by_contra hn
  have hzero : T.count = 0 := Nat.eq_zero_of_not_pos hn
  have hfirst := T.first
  have hlast := T.last
  rw [hzero] at hlast
  linarith

theorem exists_le_average (hab : a < b) (cost : Fin T.count → ℝ) (total : ℝ)
    (hcost : (∑ j, T.width j * cost j) ≤ total) :
    ∃ j, cost j ≤ total / (b - a) := by
  classical
  have hne : (Finset.univ : Finset (Fin T.count)).Nonempty :=
    ⟨⟨0, T.count_pos hab⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ cost hne
  refine ⟨j, (le_div_iff₀ (sub_pos.mpr hab)).mpr ?_⟩
  calc
    cost j * (b - a) = ∑ k, T.width k * cost j := by
      rw [← T.sum_width, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ ∑ k, T.width k * cost k :=
      Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hmin k hk) (T.width_pos k).le)
    _ ≤ total := hcost

end FinitePartition

variable {I : Type*} [Fintype I] {P : I → Type*}

theorem finite_retention_selection
    {paths : ∀ i, Finset (P i)} {flow length : ∀ i, P i → ℝ} {a : ℝ}
    (Q : CommonQuantilePartition paths flow length a) (ha : 0 < a) (ha1 : a < 1)
    (hf : ∀ i p, 0 ≤ flow i p) (hl : ∀ i p, 0 ≤ length i p)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (cutoff : Fin Q.partition.count → I → ℝ)
    (hq : ∀ j i, IsFiniteQuantile (paths i) (flow i) (length i)
      (Q.partition.right j) (cutoff j i))
    (buyCoefficient rentCoefficient : ℝ) (hb : 0 ≤ buyCoefficient) (hr : 0 ≤ rentCoefficient)
    (cost : Fin Q.partition.count → ℝ)
    (hcost : ∀ j, cost j ≤ buyCoefficient / Q.partition.right j +
      rentCoefficient * ∑ i, weight i * cutoff j i) :
    ∃ j, cost j ≤
      (buyCoefficient * Real.log (1 / a) +
        rentCoefficient * ∑ i, weight i * (∑ p ∈ paths i, flow i p * length i p)) / (1 - a) := by
  apply Q.partition.exists_le_average ha1 cost
  have hlog := mul_le_mul_of_nonneg_left (Q.partition.reciprocal_sum_le_log ha) hb
  have hquantile := mul_le_mul_of_nonneg_left (Q.weighted_mean hf hl weight hw cutoff hq) hr
  have hbound :
      (∑ j, Q.partition.width j * cost j) ≤
        buyCoefficient * (∑ j, Q.partition.width j / Q.partition.right j) +
          rentCoefficient * (∑ j, Q.partition.width j * ∑ i, weight i * cutoff j i) := by
    calc
      _ ≤ ∑ j, Q.partition.width j *
          (buyCoefficient / Q.partition.right j + rentCoefficient * ∑ i, weight i * cutoff j i) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hcost j) (Q.partition.width_pos j).le)
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hlogid : Real.log (1 / a) = Real.log 1 - Real.log a := Real.log_div one_ne_zero ha.ne'
  rw [hlogid]
  linarith

/-- The exact scalar consequence for the manuscript's objective
parameters. The finite candidate construction above supplies its means. -/
theorem objective_retention_arithmetic (H B R : ℝ) (hH : 0 ≤ H) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    (((149 / 4 : ℝ) * H * B) * Real.log (51 / 13 : ℝ) +
      (1019 / 20 : ℝ) * H * R) / (1 - (13 / 51 : ℝ)) ≤
        (342 / 5 : ℝ) * H * (B + R) := by
  have hb := mul_le_mul_of_nonneg_right objective_buying_coefficient (mul_nonneg hH hB)
  have hr := mul_le_mul_of_nonneg_right objective_rental_coefficient (mul_nonneg hH hR)
  norm_num
  nlinarith only [hb, hr]

end BuyAtBulkTight.Rounding
