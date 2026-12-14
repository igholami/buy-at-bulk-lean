import BuyAtBulkTight.WordRam.PeriodicGridIndex

/-! A consecutive block of the five actual shift events for each positive label. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def periodicRoundIndex (U shift : ℚ) : ℤ :=
  gridIndex (periodicChoice U shift).1 (periodicChoice U shift).2

theorem periodicRound_eq_indexed (U shift : ℚ) (positive : 0 < U) :
    periodicRound U shift = shift * (indexedPoint (periodicRoundIndex U shift)).value := by
  simp only [periodicRoundIndex, indexedPoint_at, periodicRound, ite_eq_left positive]

theorem periodicRound_upper_iff (U shift : ℚ) (positive : 0 < U) (shiftPositive : 0 < shift)
    (k : ℤ) :
    U ≤ shift * (indexedPoint k).value ↔ periodicRoundIndex U shift ≤ k := by
  constructor
  · intro above
    have minimal := periodicRound_minimal U shift positive shiftPositive
      (k / 5) (gridOffset k) above
    rw [periodicRound_eq_indexed U shift positive] at minimal
    exact (indexedPoint_le_iff _ _).mp ((mul_le_mul_iff_right₀ shiftPositive).mp minimal)
  · intro indices
    have points := (indexedPoint_le_iff _ _).mpr indices
    have above := (periodicRound_bounds U shift positive shiftPositive).1
    rw [periodicRound_eq_indexed U shift positive] at above
    exact above.trans (mul_le_mul_of_nonneg_left points shiftPositive.le)

theorem periodicRound_lower_iff (U shift : ℚ) (positive : 0 < U) (shiftPositive : 0 < shift)
    (k : ℤ) :
    shift * (indexedPoint k).value < U ↔ k < periodicRoundIndex U shift := by
  rw [← not_le, periodicRound_upper_iff U shift positive shiftPositive, not_le]

/-- The first grid index strictly above the label, including exact grid ties. -/
def strictGridIndex (U : ℚ) : ℤ :=
  periodicRoundIndex U 1 + if periodicRound U 1 = U then 1 else 0

theorem strictGridIndex_bounds (U : ℚ) (positive : 0 < U) :
    (indexedPoint (strictGridIndex U - 1)).value ≤ U ∧
      U < (indexedPoint (strictGridIndex U)).value := by
  have value := periodicRound_eq_indexed U 1 positive
  rw [one_mul] at value
  by_cases equal : periodicRound U 1 = U
  · simp only [strictGridIndex, ite_eq_left equal, add_sub_cancel_right]
    have current : (indexedPoint (periodicRoundIndex U 1)).value = U := value.symm.trans equal
    refine ⟨current.le, ?_⟩
    calc
      U = (indexedPoint (periodicRoundIndex U 1)).value := current.symm
      _ < (indexedPoint (periodicRoundIndex U 1 + 1)).value :=
        (indexedPoint_lt_iff _ _).mpr (by omega)
  · simp only [strictGridIndex, ite_eq_right equal, add_zero]
    constructor
    · have before := (periodicRound_lower_iff U 1 positive (by norm_num)
        (periodicRoundIndex U 1 - 1)).mpr (by omega)
      simpa only [one_mul] using before.le
    · rw [← value]
      exact lt_of_le_of_ne (periodicRound_bounds U 1 positive (by norm_num)).1
        (Ne.symm equal)

def cycleBaseIndex (U : ℚ) : ℤ := strictGridIndex U - 5

def cyclePoint (U : ℚ) (i : ℕ) : ℚ := (indexedPoint (cycleBaseIndex U + i)).value

def cycleEvent (U : ℚ) (i : Fin 5) : ℚ := U / cyclePoint U i.val

def cycleIncrement (U : ℚ) (i : Fin 5) : ℚ := cyclePoint U (i.val + 1) - cyclePoint U i.val

theorem cyclePoint_pos (U : ℚ) (i : ℕ) : 0 < cyclePoint U i := indexedPoint_pos _

theorem cyclePoint_mono (U : ℚ) : StrictMono (cyclePoint U) := by
  intro i j less
  exact (indexedPoint_lt_iff _ _).mpr (by omega)

theorem cyclePoint_period (U : ℚ) : cyclePoint U 5 = 8192 * cyclePoint U 0 := by
  simpa only [cyclePoint, Nat.cast_ofNat, Nat.cast_zero, add_zero] using
    indexedPoint_period (cycleBaseIndex U)

theorem cyclePoint_top (U : ℚ) (positive : 0 < U) :
    cyclePoint U 4 ≤ U ∧ U < cyclePoint U 5 := by
  have bounds := strictGridIndex_bounds U positive
  simpa only [cyclePoint, cycleBaseIndex, Nat.cast_ofNat,
    show strictGridIndex U - 5 + 4 = strictGridIndex U - 1 by omega,
    sub_add_cancel] using bounds

theorem cycleEvent_bounds (U : ℚ) (positive : 0 < U) (i : Fin 5) :
    1 ≤ cycleEvent U i ∧ cycleEvent U i < 8192 := by
  have pointPositive := cyclePoint_pos U i.val
  have top := cyclePoint_top U positive
  have first := (cyclePoint_mono U).monotone (show 0 ≤ i.val from Nat.zero_le _)
  have last := (cyclePoint_mono U).monotone (show i.val ≤ 4 by have := i.isLt; omega)
  constructor
  · apply (le_div_iff₀ pointPositive).mpr
    simpa only [one_mul] using last.trans top.1
  · apply (div_lt_iff₀ pointPositive).mpr
    rw [cyclePoint_period] at top
    exact top.2.trans_le (mul_le_mul_of_nonneg_left first (by norm_num))

theorem cycleEvent_identity (U : ℚ) (i : Fin 5) :
    cycleEvent U i * cyclePoint U i.val = U := by
  exact div_mul_cancel₀ _ (cyclePoint_pos U i.val).ne'

theorem cycleEvent_exact (U : ℚ) (positive : 0 < U) (i : Fin 5) :
    periodicRound U (cycleEvent U i) = U := by
  have shiftPositive := zero_lt_one.trans_le (cycleEvent_bounds U positive i).1
  apply le_antisymm
  · have above : U ≤ cycleEvent U i * cyclePoint U i.val := by rw [cycleEvent_identity]
    have minimal := periodicRound_minimal U _ positive shiftPositive
      ((cycleBaseIndex U + i.val) / 5) (gridOffset (cycleBaseIndex U + i.val)) above
    change periodicRound U (cycleEvent U i) ≤ cycleEvent U i * cyclePoint U i.val at minimal
    simpa only [cycleEvent_identity] using minimal
  · exact (periodicRound_bounds U _ positive shiftPositive).1

theorem cycleEvent_injective (U : ℚ) (positive : 0 < U) : Function.Injective (cycleEvent U) := by
  intro i j equal
  have first := cycleEvent_identity U i
  have second := cycleEvent_identity U j
  rw [equal] at first
  have shiftPositive := zero_lt_one.trans_le (cycleEvent_bounds U positive j).1
  have points : cyclePoint U i.val = cyclePoint U j.val :=
    mul_left_cancel₀ shiftPositive.ne' (first.trans second.symm)
  exact Fin.ext ((cyclePoint_mono U).injective points)

theorem cycleIncrement_nonneg (U : ℚ) (i : Fin 5) : 0 ≤ cycleIncrement U i :=
  sub_nonneg.mpr ((cyclePoint_mono U).monotone (Nat.le_succ _))

theorem cyclePoint_gap (U : ℚ) (i : ℕ) :
    cyclePoint U (i + 1) = gridGapRatio (cycleBaseIndex U + i) * cyclePoint U i := by
  simpa only [cyclePoint, Nat.cast_add, Nat.cast_one, add_assoc] using
    indexedPoint_gap (cycleBaseIndex U + i)

theorem cycleIncrement_formula (U : ℚ) (i : Fin 5) :
    cycleIncrement U i = (gridGapRatio (cycleBaseIndex U + i.val) - 1) * cyclePoint U i.val := by
  rw [cycleIncrement, cyclePoint_gap]
  ring

theorem cycleIncrement_sum (U : ℚ) : (∑ i : Fin 5, cycleIncrement U i) = 8191 * cyclePoint U 0 := by
  have telescope : (∑ i : Fin 5, cycleIncrement U i) = cyclePoint U 5 - cyclePoint U 0 := by
    simp only [cycleIncrement, Fin.sum_univ_succ]
    norm_num
  rw [telescope, cyclePoint_period]
  ring

theorem cycleIncrement_event_sum (U : ℚ) :
    (∑ i : Fin 5, cycleIncrement U i * cycleEvent U i) =
      (4 * 5 + (512 / 81 : ℚ) - 1) * U := by
  calc
    _ = ∑ i : Fin 5, (gridGapRatio (cycleBaseIndex U + i.val) - 1) * U := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cycleIncrement_formula]
      calc
        _ = (gridGapRatio (cycleBaseIndex U + i.val) - 1) *
            (cycleEvent U i * cyclePoint U i.val) := by ring
        _ = _ := by rw [cycleEvent_identity]
    _ = _ := by rw [← Finset.sum_mul, gridGapRatio_cycle]

#print axioms cycleEvent_exact
#print axioms cycleIncrement_event_sum

end BuyAtBulkTight.WordRam
