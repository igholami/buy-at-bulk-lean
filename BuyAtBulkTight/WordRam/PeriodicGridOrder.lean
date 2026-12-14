import BuyAtBulkTight.WordRam.PeriodicGrid
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Order, least-point semantics, and exact event ties

The returned periodic-grid value is the least grid point above its input.
The integer index `5*j+s` gives exactly the order of grid points.  This also
proves sixfold separation and exact handling of each of the five shift events.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def gridIndex (j : ℤ) (s : Fin 5) : ℤ := 5 * j + s.val

theorem gridPoint_later_period (j k : ℤ) (s t : Fin 5) (later : j < k) :
    6 * (gridPoint j s).value ≤ (gridPoint k t).value := by
  have small : (6 : ℚ) ^ s.val ≤ 1296 := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 6) (show s.val ≤ 4 by omega)
  have large : (1 : ℚ) ≤ 6 ^ t.val := one_le_pow₀ (by norm_num)
  have power := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
    (show 13 * (j + 1) ≤ 13 * k by omega)
  rw [next_period] at power
  have firstPositive : (0 : ℚ) < 2 ^ (13 * j) := zpow_pos (by norm_num) _
  have lastPositive : (0 : ℚ) < 2 ^ (13 * k) := zpow_pos (by norm_num) _
  have first := mul_le_mul_of_nonneg_right small firstPositive.le
  have last := mul_le_mul_of_nonneg_right large lastPositive.le
  simp only [gridPoint, Dyadic.value, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith

theorem gridPoint_later_offset (j : ℤ) (s t : Fin 5) (later : s.val < t.val) :
    6 * (gridPoint j s).value ≤ (gridPoint j t).value := by
  have powers := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 6)
    (show s.val + 1 ≤ t.val by omega)
  rw [pow_succ] at powers
  have bound := mul_le_mul_of_nonneg_right powers (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) (13 * j))
  simp only [gridPoint, Dyadic.value, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith

theorem gridPoint_separation_of_index (j k : ℤ) (s t : Fin 5)
    (later : gridIndex j s < gridIndex k t) :
    6 * (gridPoint j s).value ≤ (gridPoint k t).value := by
  have sameOrLater : j ≤ k := by unfold gridIndex at later; have := s.isLt; have := t.isLt; omega
  rcases lt_or_eq_of_le sameOrLater with h | rfl
  · exact gridPoint_later_period j k s t h
  · apply gridPoint_later_offset j s t
    unfold gridIndex at later
    omega

theorem gridPoint_lt_iff_index (j k : ℤ) (s t : Fin 5) :
    (gridPoint j s).value < (gridPoint k t).value ↔ gridIndex j s < gridIndex k t := by
  constructor
  · intro value
    by_contra bad
    have indices : gridIndex k t ≤ gridIndex j s := le_of_not_gt bad
    rcases lt_or_eq_of_le indices with h | h
    · have bound := gridPoint_separation_of_index k j t s h
      have positive := gridPoint_pos k t
      linarith
    · have same : j = k ∧ s = t := by
        unfold gridIndex at h
        have hs := s.isLt
        have ht := t.isLt
        have hj : j = k := by omega
        refine ⟨hj, Fin.ext ?_⟩
        omega
      rcases same with ⟨rfl, rfl⟩
      exact lt_irrefl _ value
  · intro indices
    have bound := gridPoint_separation_of_index j k s t indices
    have positive := gridPoint_pos j s
    linarith

theorem gridPoint_le_iff_index (j k : ℤ) (s t : Fin 5) :
    (gridPoint j s).value ≤ (gridPoint k t).value ↔ gridIndex j s ≤ gridIndex k t := by
  rw [← not_lt, gridPoint_lt_iff_index, not_lt]

theorem gridPoint_injective (j k : ℤ) (s t : Fin 5)
    (equal : (gridPoint j s).value = (gridPoint k t).value) : j = k ∧ s = t := by
  have first := (gridPoint_le_iff_index j k s t).mp equal.le
  have second := (gridPoint_le_iff_index k j t s).mp equal.ge
  unfold gridIndex at first second
  have hs := s.isLt
  have ht := t.isLt
  have hj : j = k := by omega
  exact ⟨hj, Fin.ext (by omega)⟩

theorem periodicRound_separation (U V shift : ℚ) (positive : 0 < U) (otherPositive : 0 < V)
    (shiftPositive : 0 < shift) (different : periodicRound U shift < periodicRound V shift) :
    6 * periodicRound U shift ≤ periodicRound V shift := by
  simp only [periodicRound, ite_eq_left positive, ite_eq_left otherPositive] at different ⊢
  have points := (mul_lt_mul_iff_right₀ shiftPositive).mp different
  have indices := (gridPoint_lt_iff_index _ _ _ _).mp points
  have bound := mul_le_mul_of_nonneg_left
    (gridPoint_separation_of_index _ _ _ _ indices) shiftPositive.le
  nlinarith

def gridPredecessor (j : ℤ) (s : Fin 5) : ℤ × Fin 5 :=
  if zero : s.val = 0 then (j - 1, 4) else (j, ⟨s.val - 1, by have := s.isLt; omega⟩)

theorem gridPredecessor_index (j : ℤ) (s : Fin 5) :
    gridIndex (gridPredecessor j s).1 (gridPredecessor j s).2 = gridIndex j s - 1 := by
  unfold gridPredecessor gridIndex
  split_ifs <;> simp only <;> omega

theorem gridPredecessor_maximal (j k : ℤ) (s t : Fin 5)
    (before : (gridPoint k t).value < (gridPoint j s).value) :
    (gridPoint k t).value ≤
      (gridPoint (gridPredecessor j s).1 (gridPredecessor j s).2).value := by
  rw [gridPoint_le_iff_index, gridPredecessor_index]
  have indices := (gridPoint_lt_iff_index k j t s).mp before
  omega

theorem ceilingChoice_predecessor (j : ℤ) (t : ℚ) (lower : 1 ≤ t) :
    (gridPoint (gridPredecessor (ceilingChoice j t).1 (ceilingChoice j t).2).1
      (gridPredecessor (ceilingChoice j t).1 (ceilingChoice j t).2).2).value <
      (2 : ℚ) ^ (13 * j) * t := by
  have positive : (0 : ℚ) < 2 ^ (13 * j) := zpow_pos (by norm_num) _
  have previousPositive : (0 : ℚ) < 2 ^ (13 * (j - 1)) := zpow_pos (by norm_num) _
  have previous := next_period (j - 1)
  rw [sub_add_cancel] at previous
  unfold ceilingChoice
  split_ifs <;> norm_num [gridPredecessor, gridPoint, Dyadic.value] <;> nlinarith

/-- This is the least-point property of the actual implemented rounder. -/
theorem periodicRound_minimal (U shift : ℚ) (positive : 0 < U) (shiftPositive : 0 < shift)
    (j : ℤ) (s : Fin 5) (above : U ≤ shift * (gridPoint j s).value) :
    periodicRound U shift ≤ shift * (gridPoint j s).value := by
  let q := U / shift
  let t := q / periodBase q
  have qpos : 0 < q := div_pos positive shiftPositive
  have threshold : 1 ≤ t := (le_div_iff₀ (periodBase_pos q)).mpr (by
    simpa using (periodBase_bounds q qpos).1)
  have predecessor := ceilingChoice_predecessor (periodIndex q) t threshold
  have predecessor' : shift *
      (gridPoint (gridPredecessor (periodicChoice U shift).1 (periodicChoice U shift).2).1
        (gridPredecessor (periodicChoice U shift).1 (periodicChoice U shift).2).2).value < U := by
    have scaled := mul_lt_mul_of_pos_left predecessor shiftPositive
    have identity : shift * ((2 : ℚ) ^ (13 * periodIndex q) * t) = U := by
      dsimp [q, t, periodBase]
      field_simp
    simpa only [periodicChoice, q, t, identity] using scaled
  by_contra bad
  have larger := lt_of_not_ge bad
  rw [periodicRound, ite_eq_left positive] at larger
  have points := (mul_lt_mul_iff_right₀ shiftPositive).mp larger
  have bound := mul_le_mul_of_nonneg_left
    (gridPredecessor_maximal _ _ _ _ points) shiftPositive.le
  exact (not_lt_of_ge (above.trans bound)) predecessor'

/-- The value at an event is evaluated before advancing its pointer. -/
theorem periodicRound_event (U : ℚ) (positive : 0 < U) (s : Fin 5) :
    periodicRound U (eventShift U s) = U := by
  have shiftPositive : 0 < eventShift U s := lt_of_lt_of_le zero_lt_one (eventShift_bounds U positive s).1
  apply le_antisymm
  · have above : U ≤ eventShift U s * (gridPoint (eventIndex U s) s).value := by
      rw [eventShift_identity]
    simpa only [eventShift_identity] using periodicRound_minimal U (eventShift U s) positive
      shiftPositive (eventIndex U s) s above
  · exact (periodicRound_bounds U _ positive shiftPositive).1

theorem eventShift_injective (U : ℚ) (positive : 0 < U) : Function.Injective (eventShift U) := by
  intro s t equal
  have first := eventShift_identity U s
  have second := eventShift_identity U t
  rw [equal] at first
  have shiftPositive : 0 < eventShift U t := lt_of_lt_of_le zero_lt_one (eventShift_bounds U positive t).1
  have points : (gridPoint (eventIndex U s) s).value = (gridPoint (eventIndex U t) t).value := by
    apply (mul_left_cancel₀ shiftPositive.ne')
    exact first.trans second.symm
  exact (gridPoint_injective _ _ _ _ points).2

/-- The numerical mean coefficient appearing in the five-gap calculation.
The finite averaging argument is a separate theorem. -/
theorem periodic_mean_coefficient_lt :
    (4 * 5 + (512 / 81 : ℝ) - 1) / (13 * Real.log 2) < 45 / 16 := by
  have logarithm := Real.log_two_gt_d9
  apply (div_lt_iff₀ (by positivity : 0 < 13 * Real.log 2)).mpr
  linarith

#print axioms periodicRound_separation
#print axioms periodicRound_minimal
#print axioms periodicRound_event
#print axioms eventShift_injective
#print axioms periodic_mean_coefficient_lt

end BuyAtBulkTight.WordRam
