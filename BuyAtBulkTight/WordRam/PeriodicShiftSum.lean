import BuyAtBulkTight.WordRam.PeriodicStepFunction
import BuyAtBulkTight.Rounding.ShiftAveraging

/-! Finite logarithmic averaging for the actual five-offset periodic grid. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators
open BuyAtBulkTight.Rounding
/-- Zero labels add no event; the dummy endpoint `1` is already a candidate. -/
def averagingEvent (U : ℚ) (i : Fin 5) : ℚ := if 0 < U then cycleEvent U i else 1

theorem averagingEvent_bounds (U : ℚ) (i : Fin 5) :
    1 ≤ averagingEvent U i ∧ averagingEvent U i < 8192 := by
  unfold averagingEvent
  split_ifs with positive
  · exact cycleEvent_bounds U positive i
  · norm_num

noncomputable section
attribute [local instance] Classical.propDecidable

def realCycleStep (U : ℚ) (shift : ℝ) : ℝ := (cyclePoint U 0 : ℝ) +
  ∑ i : Fin 5, if shift < (cycleEvent U i : ℝ) then (cycleIncrement U i : ℝ) else 0

def realPeriodicRound (U : ℚ) (shift : ℝ) : ℝ :=
  if 0 < U then shift * realCycleStep U shift else 0

theorem realCycleStep_nonneg (U : ℚ) (shift : ℝ) : 0 ≤ realCycleStep U shift := by
  apply add_nonneg (by exact_mod_cast (cyclePoint_pos U 0).le)
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact_mod_cast cycleIncrement_nonneg U i
  · rfl

theorem realCycleStep_rat (U shift : ℚ) : realCycleStep U (shift : ℝ) = (cycleStep U shift : ℝ) := by
  unfold realCycleStep cycleStep
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases before : shift < cycleEvent U i
  · have before' : (shift : ℝ) < (cycleEvent U i : ℝ) := by exact_mod_cast before
    simp only [ite_eq_left before, ite_eq_left before']
  · have before' : ¬ (shift : ℝ) < (cycleEvent U i : ℝ) := by exact_mod_cast before
    simp only [ite_eq_right before, ite_eq_right before', Rat.cast_zero]

theorem realPeriodicRound_rat (U shift : ℚ) (nonnegative : 0 ≤ U)
    (shiftLower : 1 ≤ shift) (shiftUpper : shift < 8192) :
    realPeriodicRound U (shift : ℝ) = (periodicRound U shift : ℝ) := by
  by_cases positive : 0 < U
  · rw [realPeriodicRound, ite_eq_left positive,
      periodicRound_step U shift positive shiftLower shiftUpper, Rat.cast_mul,
      realCycleStep_rat]
  · have zero : U = 0 := le_antisymm (le_of_not_gt positive) nonnegative
    simp [zero, realPeriodicRound]

private theorem finite_step_area (T : FinitePartition 1 8192) (base : ℝ)
    (increment event : Fin 5 → ℝ) (bounds : ∀ i, 1 ≤ event i ∧ event i ≤ 8192)
    (noInterior : ∀ i j, ¬ (T.left j < event i ∧ event i < T.right j)) :
    (∑ j, T.width j * (base + ∑ i : Fin 5, if T.left j < event i then increment i else 0)) =
      8191 * base + ∑ i : Fin 5, increment i * (event i - 1) := by
  calc
    _ = ∑ j, (base * T.width j + ∑ i : Fin 5,
        increment i * (if T.left j < event i then T.width j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
    _ = base * (∑ j, T.width j) + ∑ i : Fin 5,
        increment i * (∑ j, if T.left j < event i then T.width j else 0) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ = _ := by
      have totalWidth : (∑ j, T.width j) = 8191 := by rw [T.sum_width]; norm_num
      have prefixes (i : Fin 5) :
          (∑ j, if T.left j < event i then T.width j else 0) = event i - 1 :=
        T.prefix_width (event i) (bounds i).1 (bounds i).2 (noInterior i)
      simp only [totalWidth, prefixes]
      ring

theorem periodic_cycle_area (U : ℚ) (positive : 0 < U) (T : FinitePartition 1 8192)
    (noInterior : ∀ i j, ¬ (T.left j < (cycleEvent U i : ℝ) ∧
      (cycleEvent U i : ℝ) < T.right j)) :
    (∑ j, T.width j * realCycleStep U (T.left j)) =
      (4 * 5 + (512 / 81 : ℝ) - 1) * (U : ℝ) := by
  have bounds (i : Fin 5) : (1 : ℝ) ≤ (cycleEvent U i : ℝ) ∧ (cycleEvent U i : ℝ) ≤ 8192 := by
    exact_mod_cast (show 1 ≤ cycleEvent U i ∧ cycleEvent U i ≤ 8192 from
      ⟨(cycleEvent_bounds U positive i).1, (cycleEvent_bounds U positive i).2.le⟩)
  have increments : (∑ i : Fin 5, (cycleIncrement U i : ℝ)) = 8191 * (cyclePoint U 0 : ℝ) := by
    exact_mod_cast cycleIncrement_sum U
  have events : (∑ i : Fin 5, (cycleIncrement U i : ℝ) * (cycleEvent U i : ℝ)) =
      (4 * 5 + (512 / 81 : ℝ) - 1) * (U : ℝ) := by
    have identity := congrArg (fun q : ℚ => (q : ℝ)) (cycleIncrement_event_sum U)
    push_cast at identity
    norm_num at identity ⊢
    exact identity
  simp only [realCycleStep]
  rw [finite_step_area T (cyclePoint U 0 : ℝ) (fun i => (cycleIncrement U i : ℝ))
    (fun i => (cycleEvent U i : ℝ)) bounds noInterior]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, increments, events]
  ring

theorem periodic_finite_shift_sum (U : ℚ) (nonnegative : 0 ≤ U)
    (T : FinitePartition 1 8192)
    (noInterior : ∀ i j, ¬ (T.left j < (averagingEvent U i : ℝ) ∧
      (averagingEvent U i : ℝ) < T.right j)) :
    (∑ j, T.logWidth j * realPeriodicRound U (T.left j)) ≤
      (4 * 5 + (512 / 81 : ℝ) - 1) * (U : ℝ) := by
  by_cases positive : 0 < U
  · have events : ∀ i j, ¬ (T.left j < (cycleEvent U i : ℝ) ∧
        (cycleEvent U i : ℝ) < T.right j) := by
      simpa only [averagingEvent, ite_eq_left positive] using noInterior
    calc
      _ = ∑ j, (T.left j * T.logWidth j) * realCycleStep U (T.left j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [realPeriodicRound, ite_eq_left positive]
        ring
      _ ≤ ∑ j, T.width j * realCycleStep U (T.left j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (T.left_logWidth_le (by norm_num) j) (realCycleStep_nonneg U (T.left j))
      _ = _ := periodic_cycle_area U positive T events
  · have zero : U = 0 := le_antisymm (le_of_not_gt positive) nonnegative
    simp [zero, realPeriodicRound]

#print axioms periodic_finite_shift_sum

end
end BuyAtBulkTight.WordRam
