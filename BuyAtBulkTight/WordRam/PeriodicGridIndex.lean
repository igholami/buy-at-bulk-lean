import BuyAtBulkTight.WordRam.PeriodicGridOrder
import Mathlib.Tactic.IntervalCases

/-! Integer indexing of the five-offset grid and its exact cycle of gaps. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def gridOffset (k : ℤ) : Fin 5 :=
  ⟨(k % 5).toNat, by
    have lower := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    have upper := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
    omega⟩

def indexedPoint (k : ℤ) : Dyadic := gridPoint (k / 5) (gridOffset k)

theorem indexedPoint_index (k : ℤ) : gridIndex (k / 5) (gridOffset k) = k := by
  have lower := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
  unfold gridIndex gridOffset
  dsimp only
  omega

theorem indexedPoint_at (j : ℤ) (s : Fin 5) :
    indexedPoint (gridIndex j s) = gridPoint j s := by
  have offset := s.isLt
  have period : gridIndex j s / 5 = j := by unfold gridIndex; omega
  have remainder : gridOffset (gridIndex j s) = s := by
    apply Fin.ext
    unfold gridOffset gridIndex
    dsimp only
    omega
  simp only [indexedPoint, period, remainder]

theorem indexedPoint_pos (k : ℤ) : 0 < (indexedPoint k).value :=
  gridPoint_pos _ _

theorem indexedPoint_lt_iff (j k : ℤ) :
    (indexedPoint j).value < (indexedPoint k).value ↔ j < k := by
  rw [indexedPoint, indexedPoint, gridPoint_lt_iff_index,
    indexedPoint_index, indexedPoint_index]

theorem indexedPoint_le_iff (j k : ℤ) :
    (indexedPoint j).value ≤ (indexedPoint k).value ↔ j ≤ k := by
  rw [← not_lt, indexedPoint_lt_iff, not_lt]

theorem indexedPoint_period (k : ℤ) :
    (indexedPoint (k + 5)).value = 8192 * (indexedPoint k).value := by
  have period : (k + 5) / 5 = k / 5 + 1 := by omega
  have offset : gridOffset (k + 5) = gridOffset k := by
    apply Fin.ext
    unfold gridOffset
    dsimp only
    omega
  simp only [indexedPoint, period, offset, gridPoint, Dyadic.value]
  rw [next_period]
  ring

def gridGapRatio (k : ℤ) : ℚ := if k % 5 = 4 then 512 / 81 else 6

private theorem indexedPoint_gap_at (j : ℤ) (s : Fin 5) :
    (indexedPoint (gridIndex j s + 1)).value =
      (if s.val = 4 then (512 / 81 : ℚ) else 6) * (gridPoint j s).value := by
  by_cases last : s.val = 4
  · have same : s = 4 := Fin.ext last
    subst s
    have index : gridIndex j 4 + 1 = gridIndex (j + 1) 0 := by unfold gridIndex; omega
    rw [index, indexedPoint_at]
    norm_num [gridPoint, Dyadic.value, next_period]
    ring
  · let next : Fin 5 := ⟨s.val + 1, by have := s.isLt; omega⟩
    have index : gridIndex j s + 1 = gridIndex j next := by unfold gridIndex; dsimp [next]; omega
    rw [index, indexedPoint_at, ite_eq_right last]
    simp only [gridPoint, Dyadic.value, next, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_succ]
    ring

theorem indexedPoint_gap (k : ℤ) :
    (indexedPoint (k + 1)).value = gridGapRatio k * (indexedPoint k).value := by
  have gap := indexedPoint_gap_at (k / 5) (gridOffset k)
  rw [indexedPoint_index] at gap
  have remainder : (gridOffset k).val = 4 ↔ k % 5 = 4 := by
    have lower := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    unfold gridOffset
    dsimp only
    omega
  simpa only [gridGapRatio, indexedPoint, remainder] using gap

theorem gridGapRatio_pos (k : ℤ) : 0 < gridGapRatio k := by
  unfold gridGapRatio
  split_ifs <;> norm_num

theorem gridGapRatio_ge_six (k : ℤ) : 6 ≤ gridGapRatio k := by
  unfold gridGapRatio
  split_ifs <;> norm_num

theorem gridGapRatio_cycle (k : ℤ) :
    (∑ i : Fin 5, (gridGapRatio (k + i.val) - 1)) = 4 * 5 + (512 / 81 : ℚ) - 1 := by
  have lower := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
  have upper := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
  generalize remainder : k % 5 = r at lower upper
  interval_cases r <;>
    norm_num [Fin.sum_univ_succ, gridGapRatio, Int.add_emod, remainder]

#print axioms indexedPoint_gap
#print axioms gridGapRatio_cycle

end BuyAtBulkTight.WordRam
