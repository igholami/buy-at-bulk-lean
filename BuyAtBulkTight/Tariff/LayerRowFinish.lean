import BuyAtBulkTight.Tariff.LayerArrayState

/-! Advance the original-throughput pointer and completed-row counter. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerArray
open OAI.Optimization.LinearProgramming RAM RAM.Block

def finish : Block := .seq (.op (.incr 6 6)) (.op (.incr 15 15))
def finished (m : Memory ℚ) : Memory ℚ :=
  (m.putIndex 6 (m.index 6+1)).putIndex 15 (m.index 15+1)

theorem finish_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) finish m 2 (finished m) := by
  have first := increment m safe 6 6
  have second := increment _ first.safe_end 15 15
  simpa [finish, finished, Memory.putIndex] using first.seq second

theorem finished_six (m : Memory ℚ) : (finished m).index 6 = m.index 6+1 := by
  simp [finished, Memory.putIndex]

theorem finished_fifteen (m : Memory ℚ) : (finished m).index 15 = m.index 15+1 := by
  simp [finished, Memory.putIndex]

theorem finished_frame (m : Memory ℚ) (j : ℕ) (six : j ≠ 6) (fifteen : j ≠ 15) :
    (finished m).index j = m.index j := by
  simp only [finished, Memory.putIndex, Function.update_of_ne six,
    Function.update_of_ne fifteen]

end BuyAtBulkTight.Tariff.RationalMachine.LayerArray
