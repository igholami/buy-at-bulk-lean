import BuyAtBulkTight.Tariff.RationalMachineOps

/-! Four ordinary memory instructions copy two source coordinates into two
separate output cells. The second source may share the first source, but it
cannot be overwritten by the first destination. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.CopyPair
open OAI.Optimization.LinearProgramming RAM RAM.Block

def block : Block := .seq (.op (.load 0 6)) (.seq (.op (.store 7 0))
  (.seq (.op (.load 0 8)) (.op (.store 12 0))))

def first (m : Memory ℚ) : Memory ℚ := m.putData 0 (m.data (m.index 6))
def second (m : Memory ℚ) : Memory ℚ := (first m).putData (m.index 7) (m.data (m.index 6))
def third (m : Memory ℚ) : Memory ℚ := (second m).putData 0 (m.data (m.index 8))
def result (m : Memory ℚ) : Memory ℚ := (third m).putData (m.index 12) (m.data (m.index 8))

theorem result_index (m : Memory ℚ) : (result m).index = m.index := rfl

theorem second_read (m : Memory ℚ) (source : 1 ≤ m.index 8) (different : m.index 8 ≠ m.index 7) :
    (second m).data (m.index 8) = m.data (m.index 8) := by
  simp only [second, first, Memory.putData, Function.update_of_ne different,
    Function.update_of_ne (show m.index 8 ≠ 0 by omega)]

theorem block_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m)
    (secondSource : 1 ≤ m.index 8) (different : m.index 8 ≠ m.index 7) :
    Eval (Bounded B) block m 4 (result m) := by
  have a : Eval (Bounded B) (.op (.load 0 6)) m 1 (first m) := load m safe 0 6
  have b : Eval (Bounded B) (.op (.store 7 0)) (first m) 1 (second m) := by
    simpa [first, second, Memory.putData] using store (first m) a.safe_end 7 0
  have c : Eval (Bounded B) (.op (.load 0 8)) (second m) 1 (third m) := by
    simpa only [third, show (second m).index = m.index from rfl, second_read m secondSource different]
      using load (second m) b.safe_end 0 8
  have d : Eval (Bounded B) (.op (.store 12 0)) (third m) 1 (result m) := by
    simpa [third, result, second, first, Memory.putData] using store (third m) c.safe_end 12 0
  exact a.seq (b.seq (c.seq d))

theorem output (m : Memory ℚ) (firstDest : 1 ≤ m.index 7)
    (separate : m.index 7 ≠ m.index 12) :
    (result m).data (m.index 7) = m.data (m.index 6) ∧
      (result m).data (m.index 12) = m.data (m.index 8) := by
  constructor
  · simp only [result, third, second, first, Memory.putData,
      Function.update_of_ne separate, Function.update_of_ne (show m.index 7 ≠ 0 by omega),
      Function.update_self]
  · simp only [result, Memory.putData, Function.update_self]

theorem frame (m : Memory ℚ) (k : ℕ) (low : 1 ≤ k)
    (firstDifferent : k ≠ m.index 7) (secondDifferent : k ≠ m.index 12) :
    (result m).data k = m.data k := by
  simp only [result, third, second, first, Memory.putData,
    Function.update_of_ne firstDifferent, Function.update_of_ne secondDifferent,
    Function.update_of_ne (show k ≠ 0 by omega)]

end BuyAtBulkTight.Tariff.RationalMachine.CopyPair

#print axioms BuyAtBulkTight.Tariff.RationalMachine.CopyPair.block_correct
