import BuyAtBulkTight.WordRam.PeriodicEventBlock

/-! The actual least-point rounder as a five-event step function. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def cycleStep (U shift : ℚ) : ℚ := cyclePoint U 0 +
  ∑ i : Fin 5, if shift < cycleEvent U i then cycleIncrement U i else 0

theorem cycleStep_pos (U shift : ℚ) : 0 < cycleStep U shift := by
  apply add_pos_of_pos_of_nonneg (cyclePoint_pos U 0)
  exact Finset.sum_nonneg fun i _ => by split_ifs; exact cycleIncrement_nonneg U i; rfl

theorem periodicRoundIndex_cycle_bounds (U shift : ℚ) (positive : 0 < U)
    (shiftLower : 1 ≤ shift) (shiftUpper : shift < 8192) :
    cycleBaseIndex U ≤ periodicRoundIndex U shift ∧
      periodicRoundIndex U shift ≤ cycleBaseIndex U + 5 := by
  have shiftPositive := zero_lt_one.trans_le shiftLower
  have top := cyclePoint_top U positive
  constructor
  · have previous : shift * (indexedPoint (cycleBaseIndex U - 1)).value < U := by
      calc
        _ < 8192 * (indexedPoint (cycleBaseIndex U - 1)).value :=
          mul_lt_mul_of_pos_right shiftUpper (indexedPoint_pos _)
        _ = cyclePoint U 4 := by
          rw [← indexedPoint_period]
          congr 2
          omega
        _ ≤ U := top.1
    have indices := (periodicRound_lower_iff U shift positive shiftPositive _).mp previous
    omega
  · apply (periodicRound_upper_iff U shift positive shiftPositive _).mp
    change U ≤ shift * cyclePoint U 5
    have increase := mul_le_mul_of_nonneg_right shiftLower (cyclePoint_pos U 5).le
    rw [one_mul] at increase
    exact top.2.le.trans increase

private theorem prefix_five_differences (f : ℕ → ℚ) (j : ℕ) (bound : j ≤ 5) :
    (∑ i : Fin 5, if i.val < j then f (i.val + 1) - f i.val else 0) = f j - f 0 := by
  interval_cases j <;> norm_num [Fin.sum_univ_succ] <;> ring

/-- Every jump uses a strict comparison, so the new lower bucket is used at
the event itself. This is the actual semantics of `periodicRound`. -/
theorem periodicRound_step (U shift : ℚ) (positive : 0 < U)
    (shiftLower : 1 ≤ shift) (shiftUpper : shift < 8192) :
    periodicRound U shift = shift * cycleStep U shift := by
  have shiftPositive := zero_lt_one.trans_le shiftLower
  have bounds := periodicRoundIndex_cycle_bounds U shift positive shiftLower shiftUpper
  let j := (periodicRoundIndex U shift - cycleBaseIndex U).toNat
  have bound : j ≤ 5 := by dsimp [j]; omega
  have index : periodicRoundIndex U shift = cycleBaseIndex U + j := by dsimp [j]; omega
  have event (i : Fin 5) : shift < cycleEvent U i ↔ i.val < j := by
    rw [cycleEvent, lt_div_iff₀ (cyclePoint_pos U i.val)]
    change shift * (indexedPoint (cycleBaseIndex U + i.val)).value < U ↔ i.val < j
    rw [periodicRound_lower_iff U shift positive shiftPositive, index]
    omega
  have step : cycleStep U shift = cyclePoint U j := by
    simp only [cycleStep, event, cycleIncrement]
    rw [prefix_five_differences _ j bound]
    ring
  rw [periodicRound_eq_indexed U shift positive, step, index]
  rfl

#print axioms periodicRound_step

end BuyAtBulkTight.WordRam
