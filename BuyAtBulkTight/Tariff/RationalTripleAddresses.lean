import BuyAtBulkTight.Tariff.RationalTripleKernel

/-! Read the next three source addresses from the index bank. The record
pointer is index register four, and record cells start at address six. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def readTriple : Block :=
  .seq (.op (.addrLoad 0 4)) (.seq (.op (.incr 4 4))
    (.seq (.op (.addrLoad 1 4)) (.seq (.op (.incr 4 4))
      (.seq (.op (.addrLoad 2 4)) (.op (.incr 4 4))))))

def readTripleResult (m : Memory ℚ) : Memory ℚ :=
  let s1 := m.putIndex 0 (m.index (m.index 4))
  let s2 := s1.putIndex 4 (m.index 4 + 1)
  let s3 := s2.putIndex 1 (m.index (m.index 4 + 1))
  let s4 := s3.putIndex 4 (m.index 4 + 2)
  let s5 := s4.putIndex 2 (m.index (m.index 4 + 2))
  s5.putIndex 4 (m.index 4 + 3)

theorem readTriple_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m)
    (base : 6 ≤ m.index 4) : Eval (Bounded B) readTriple m 6 (readTripleResult m) := by
  let s1 := m.putIndex 0 (m.index (m.index 4))
  let s2 := s1.putIndex 4 (m.index 4 + 1)
  let s3 := s2.putIndex 1 (m.index (m.index 4 + 1))
  let s4 := s3.putIndex 4 (m.index 4 + 2)
  let s5 := s4.putIndex 2 (m.index (m.index 4 + 2))
  have h1 := indexLoad m safe 0 4
  have h2 : Eval (Bounded B) (.op (.incr 4 4)) s1 1 s2 := by
    simpa [s1, s2, Memory.putIndex] using increment s1 h1.safe_end 4 4
  have read1 : s2.index (s2.index 4) = m.index (m.index 4 + 1) := by
    have ne0 : m.index 4 + 1 ≠ 0 := by omega
    have ne4 : m.index 4 + 1 ≠ 4 := by omega
    simp only [s2, s1, Memory.putIndex, Function.update_self,
      Function.update_of_ne ne4, Function.update_of_ne ne0]
  have h3 : Eval (Bounded B) (.op (.addrLoad 1 4)) s2 1 s3 := by
    simpa only [read1] using indexLoad s2 h2.safe_end 1 4
  have h4 : Eval (Bounded B) (.op (.incr 4 4)) s3 1 s4 := by
    simpa [s3, s2, s1, s4, Memory.putIndex, Nat.add_assoc] using increment s3 h3.safe_end 4 4
  have read2 : s4.index (s4.index 4) = m.index (m.index 4 + 2) := by
    have ne0 : m.index 4 + 2 ≠ 0 := by omega
    have ne1 : m.index 4 + 2 ≠ 1 := by omega
    have ne4 : m.index 4 + 2 ≠ 4 := by omega
    simp only [s4, s3, s2, s1, Memory.putIndex, Function.update_self,
      Function.update_of_ne ne4, Function.update_of_ne ne1, Function.update_of_ne ne0]
  have h5 : Eval (Bounded B) (.op (.addrLoad 2 4)) s4 1 s5 := by
    simpa only [read2] using indexLoad s4 h4.safe_end 2 4
  have h6 : Eval (Bounded B) (.op (.incr 4 4)) s5 1 (readTripleResult m) := by
    simpa [s5, s4, s3, s2, s1, readTripleResult, Memory.putIndex, Nat.add_assoc] using
      increment s5 h5.safe_end 4 4
  exact h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))

theorem readTripleResult_data (m : Memory ℚ) : (readTripleResult m).data = m.data := rfl

theorem readTripleResult_address (m : Memory ℚ) (i : ℕ) (less : i < 3) :
    (readTripleResult m).index i = m.index (m.index 4 + i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> simp [readTripleResult, Memory.putIndex]

theorem readTripleResult_pointer (m : Memory ℚ) :
    (readTripleResult m).index 4 = m.index 4 + 3 := by
  simp [readTripleResult, Memory.putIndex]

theorem readTripleResult_output (m : Memory ℚ) :
    (readTripleResult m).index 3 = m.index 3 := by
  simp [readTripleResult, Memory.putIndex]

theorem readTripleResult_frame (m : Memory ℚ) (i : ℕ) (low : 5 ≤ i) :
    (readTripleResult m).index i = m.index i := by
  have ne0 : i ≠ 0 := by omega
  have ne1 : i ≠ 1 := by omega
  have ne2 : i ≠ 2 := by omega
  have ne4 : i ≠ 4 := by omega
  simp only [readTripleResult, Memory.putIndex, Function.update_of_ne ne0,
    Function.update_of_ne ne1, Function.update_of_ne ne2, Function.update_of_ne ne4]

end BuyAtBulkTight.Tariff.RationalMachine
