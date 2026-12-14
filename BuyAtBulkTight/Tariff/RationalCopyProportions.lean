import BuyAtBulkTight.Tariff.RationalAllocation
import BuyAtBulkTight.Tariff.SplitWeights

/-! Rational copy proportions for the exact sorted throughput layers.
The zero-throughput branch uses the dummy copy, whose opening is zero. -/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.RationalCopies
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {h : ℕ}

def width (z : Fin h → ℚ) : ThroughputLayers.Copy h → ℚ
  | none => 0
  | some j => rationalWidth z j

def usage (z : Fin h → ℚ) (i : Fin h) : ThroughputLayers.Copy h → ℚ
  | none => 0
  | some j => if ((rationalLayerOrder z).symm i).val ≤ j.val then rationalWidth z j else 0

def proportion (z : Fin h → ℚ) (i : Fin h) (j : ThroughputLayers.Copy h) : ℚ :=
  if 0 < z i then usage z i j / z i else if j = none then 1 else 0

variable (z demand : Fin h → ℚ) (nonnegative : ∀ i, 0 ≤ z i)
  (bounded : ∀ i, z i ≤ 1) (positive : ∀ i, 0 < demand i)
include nonnegative bounded positive

theorem width_cast (j : ThroughputLayers.Copy h) :
    (width z j : ℝ) = (rationalLayers z demand nonnegative bounded positive).copyWidth j := by
  cases j with
  | none => simp [width, ThroughputLayers.copyWidth]
  | some j => exact rationalLayers.width_cast z demand nonnegative bounded positive j

theorem usage_cast (i : Fin h) (j : ThroughputLayers.Copy h) :
    (usage z i j : ℝ) = (rationalLayers z demand nonnegative bounded positive).copyUsage
      ((rationalLayerOrder z).symm i) j := by
  cases j with
  | none => simp [usage, ThroughputLayers.copyUsage]
  | some j =>
    simp only [usage, ThroughputLayers.copyUsage, ThroughputLayers.usage]
    split_ifs
    · exact rationalLayers.width_cast z demand nonnegative bounded positive j
    · simp

theorem throughput_rank (i : Fin h) :
    (rationalLayers z demand nonnegative bounded positive).throughput
        ((rationalLayerOrder z).symm i).val = (z i : ℝ) :=
  sortedLayers.throughput_rank _ _ _ _ _ i

theorem demand_rank (i : Fin h) :
    (rationalLayers z demand nonnegative bounded positive).demand
        ((rationalLayerOrder z).symm i).val = (demand i : ℝ) :=
  sortedLayers.demand_rank _ _ _ _ _ i

theorem proportion_cast (i : Fin h) (j : ThroughputLayers.Copy h) :
    (proportion z i j : ℝ) = (rationalLayers z demand nonnegative bounded positive).proportions
      ((rationalLayerOrder z).symm i) j := by
  unfold ThroughputLayers.proportions splitProbability
  rw [throughput_rank z demand nonnegative bounded positive]
  by_cases pos : 0 < z i
  · have realPos : (0 : ℝ) < z i := by exact_mod_cast pos
    simp only [proportion, pos, realPos, ↓reduceIte, Rat.cast_div]
    rw [usage_cast z demand nonnegative bounded positive]
  · have realNonpos : ¬(0 : ℝ) < z i := by exact_mod_cast pos
    simp only [proportion, pos, realNonpos, ↓reduceIte]
    split_ifs <;> norm_num

theorem width_bounds (j : ThroughputLayers.Copy h) : 0 ≤ width z j ∧ width z j ≤ 1 := by
  have lo := (rationalLayers z demand nonnegative bounded positive).copyWidth_nonneg j
  have hi := (rationalLayers z demand nonnegative bounded positive).copyWidth_le_one j
  rw [← width_cast z demand nonnegative bounded positive] at lo hi
  exact_mod_cast And.intro lo hi

theorem proportion_nonnegative (i : Fin h) (j : ThroughputLayers.Copy h) : 0 ≤ proportion z i j := by
  have real := (rationalLayers z demand nonnegative bounded positive).proportions_nonneg
    ((rationalLayerOrder z).symm i) j
  rw [← proportion_cast z demand nonnegative bounded positive] at real
  exact_mod_cast real

theorem proportion_total (i : Fin h) : (∑ j, proportion z i j) = 1 := by
  have real : (∑ j, (proportion z i j : ℝ)) = 1 := by
    simp_rw [proportion_cast z demand nonnegative bounded positive]
    exact (rationalLayers z demand nonnegative bounded positive).proportions_total _
  exact_mod_cast real

theorem proportion_usage (i : Fin h) (j : ThroughputLayers.Copy h) :
    proportion z i j * z i = usage z i j := by
  have real := (rationalLayers z demand nonnegative bounded positive).proportions_usage
    ((rationalLayerOrder z).symm i) j
  rw [← proportion_cast z demand nonnegative bounded positive,
    throughput_rank z demand nonnegative bounded positive,
    ← usage_cast z demand nonnegative bounded positive] at real
  exact_mod_cast real

theorem proportion_capacity (i : Fin h) (j : ThroughputLayers.Copy h) :
    proportion z i j * z i ≤ width z j := by
  have real := (rationalLayers z demand nonnegative bounded positive).copyUsage_le_width
    ((rationalLayerOrder z).symm i) j
  rw [← usage_cast z demand nonnegative bounded positive,
    ← width_cast z demand nonnegative bounded positive] at real
  rw [proportion_usage z demand nonnegative bounded positive]
  exact_mod_cast real

theorem weighted_copy_load (j : ThroughputLayers.Copy h) :
    (∑ i, (demand i : ℝ) * ((proportion z i j * z i : ℚ) : ℝ)) =
      (rationalLayers z demand nonnegative bounded positive).copyWidth j *
        (rationalLayers z demand nonnegative bounded positive).copyLoad j := by
  simp_rw [proportion_usage z demand nonnegative bounded positive,
    usage_cast z demand nonnegative bounded positive]
  calc
    _ = ∑ i, (rationalLayers z demand nonnegative bounded positive).demand
        ((rationalLayerOrder z).symm i).val *
      (rationalLayers z demand nonnegative bounded positive).copyUsage
        ((rationalLayerOrder z).symm i) j := by
      simp_rw [demand_rank z demand nonnegative bounded positive]
    _ = ∑ i : Fin h, (rationalLayers z demand nonnegative bounded positive).demand i.val *
        (rationalLayers z demand nonnegative bounded positive).copyUsage i j :=
      Equiv.sum_comp (rationalLayerOrder z).symm (fun i : Fin h =>
        (rationalLayers z demand nonnegative bounded positive).demand i.val *
          (rationalLayers z demand nonnegative bounded positive).copyUsage i j)
    _ = _ := (rationalLayers z demand nonnegative bounded positive).copy_fractional_load j

end BuyAtBulkTight.Tariff.RationalCopies

#print axioms BuyAtBulkTight.Tariff.RationalCopies.weighted_copy_load
