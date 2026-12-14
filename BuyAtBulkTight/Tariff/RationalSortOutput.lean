import BuyAtBulkTight.Tariff.RationalMachineOps

/-! Actual output-array append in the selection sort. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

def appendOutputBlock : Block := .seq (.op (.store 8 0))
  (.seq (.op (.incr 8 8)) (.op (.incr 9 9)))

def appended (m : Memory ℚ) : Memory ℚ :=
  ((m.putData (m.index 8) (m.data 0)).putIndex 8 (m.index 8+1)).putIndex 9 (m.index 9+1)

theorem appendOutput_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) appendOutputBlock m 3 (appended m) := by
  have first := store m safe 8 0
  have second := increment _ first.safe_end 8 8
  have third := increment _ second.safe_end 9 9
  exact first.seq (second.seq third)

theorem appended_pointers (m : Memory ℚ) :
    (appended m).index 8 = m.index 8+1 ∧ (appended m).index 9 = m.index 9+1 := by
  simp [appended, Memory.putIndex]

theorem appended_index_frame (m : Memory ℚ) (j : ℕ) (eight : j ≠ 8) (nine : j ≠ 9) :
    (appended m).index j = m.index j := by
  simp only [appended, Memory.putIndex, Memory.putData,
    Function.update_of_ne eight, Function.update_of_ne nine]

theorem appended_output (m : Memory ℚ) : (appended m).data (m.index 8) = m.data 0 := by
  simp [appended, Memory.putIndex, Memory.putData]

theorem appended_data_frame (m : Memory ℚ) (j : ℕ) (different : j ≠ m.index 8) :
    (appended m).data j = m.data j := by
  simp only [appended, Memory.putIndex, Memory.putData, Function.update_of_ne different]

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan
