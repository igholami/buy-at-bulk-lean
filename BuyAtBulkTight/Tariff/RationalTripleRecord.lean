import BuyAtBulkTight.Tariff.RationalTripleAddresses

/-! A thirteen-instruction address-record/product step. The input record
contains source addresses; the output value is computed from the actual
scalar cells at those addresses. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def productRecord : Block :=
  .seq readTriple (.seq tripleProduct (.op (.incr 3 3)))

def recordValue (m : Memory ℚ) : ℚ :=
  m.data (m.index (m.index 4)) * m.data (m.index (m.index 4 + 1)) *
    m.data (m.index (m.index 4 + 2))

def recordResult (m : Memory ℚ) : Memory ℚ :=
  (tripleResult (readTripleResult m)).putIndex 3 (m.index 3 + 1)

theorem productRecord_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (3+10*B) m)
    (base : 6 ≤ m.index 4)
    (addr : ∀ i < 3, 3 ≤ m.index (m.index 4 + i))
    (bits : ∀ i < 3, ratBits (m.data (m.index (m.index 4+i))) ≤ B) :
    Eval (Bounded (3+10*B)) productRecord m 13 (recordResult m) := by
  have readRun := readTriple_correct m (3+10*B) safe base
  have sourceAddresses : ∀ i < 3, 3 ≤ (readTripleResult m).index i := by
    intro i less
    rw [readTripleResult_address m i less]
    exact addr i less
  have sourceBits : ∀ i < 3,
      ratBits ((readTripleResult m).data ((readTripleResult m).index i)) ≤ B := by
    intro i less
    rw [readTripleResult_address m i less, readTripleResult_data]
    exact bits i less
  have productRun := tripleProduct_correct (readTripleResult m) B readRun.safe_end sourceAddresses sourceBits
  have advance : Eval (Bounded (3+10*B)) (.op (.incr 3 3))
      (tripleResult (readTripleResult m)) 1 (recordResult m) := by
    simpa only [recordResult, tripleResult_index, readTripleResult_output] using
      increment (tripleResult (readTripleResult m)) productRun.safe_end 3 3
  exact readRun.seq (productRun.seq advance)

theorem recordResult_output_pointer (m : Memory ℚ) :
    (recordResult m).index 3 = m.index 3 + 1 := by
  simp only [recordResult, Memory.putIndex, Function.update_self]

theorem recordResult_record_pointer (m : Memory ℚ) :
    (recordResult m).index 4 = m.index 4 + 3 := by
  simp only [recordResult, Memory.putIndex, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3),
    tripleResult_index, readTripleResult_pointer]

theorem recordResult_index_frame (m : Memory ℚ) (i : ℕ) (low : 5 ≤ i) :
    (recordResult m).index i = m.index i := by
  have ne3 : i ≠ 3 := by omega
  simp only [recordResult, Memory.putIndex, Function.update_of_ne ne3, tripleResult_index,
    readTripleResult_frame m i low]

theorem recordResult_output_value (m : Memory ℚ) :
    (recordResult m).data (m.index 3) = recordValue m := by
  have value := tripleResult_output (readTripleResult m)
  simpa only [recordResult, Memory.putIndex, recordValue, readTripleResult_output,
    readTripleResult_data, readTripleResult_address m 0 (by decide),
    readTripleResult_address m 1 (by decide), readTripleResult_address m 2 (by decide),
    Nat.add_zero] using value

theorem recordResult_data_frame (m : Memory ℚ) (j : ℕ) (low : 3 ≤ j)
    (output : j ≠ m.index 3) : (recordResult m).data j = m.data j := by
  have different : j ≠ (readTripleResult m).index 3 := by
    rw [readTripleResult_output]
    exact output
  have frame := tripleResult_frame (readTripleResult m) j low different
  simpa only [recordResult, Memory.putIndex, readTripleResult_data] using frame

end BuyAtBulkTight.Tariff.RationalMachine

#print axioms BuyAtBulkTight.Tariff.RationalMachine.productRecord_correct
