import BuyAtBulkTight.Tariff.RationalMaxProgram

/-! Actual index-bank update after a maximum scan. Two bounded subtraction
loops locate the chosen flag from the end pointer; no unit-cost index
arithmetic beyond the RAM's ordinary increment/decrement operations is used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

def prepareMark : Block := .seq (.op (.addrCopy 4 10))
  (.seq (.op (.addrCopy 16 6)) (.op (.addrConst 15 0)))

def markPrepared (m : Memory ℚ) : Memory ℚ :=
  ((m.putIndex 4 (m.index 10)).putIndex 16 (m.index 6)).putIndex 15 0

theorem prepareMark_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) prepareMark m 3 (markPrepared m) := by
  have first := indexCopy m safe 4 10
  have second := indexCopy _ first.safe_end 16 6
  have third : Eval (Bounded B) (.op (.addrConst 15 0)) _ 1 (markPrepared m) :=
    .op second.safe_end (second.safe_end.putIndex _ _) (fun _ => rfl)
  exact first.seq (second.seq third)

theorem markPrepared_frame (m : Memory ℚ) (j : ℕ) (four : j ≠ 4)
    (fifteen : j ≠ 15) (sixteen : j ≠ 16) : (markPrepared m).index j = m.index j := by
  simp only [markPrepared, Memory.putIndex, Function.update_of_ne four,
    Function.update_of_ne fifteen, Function.update_of_ne sixteen]

def markBest : Block := .seq prepareMark
  (.seq (Tape.countLoop false 4 16 15)
    (.seq (Tape.countLoop false 5 4 15) (.op (.addrStore 5 14))))

theorem markBest_correct (m : Memory ℚ) (B h flags best : ℕ)
    (safe : Bounded B m) (size : m.index 10 = h) (chosen : m.index 6 = best)
    (within : best ≤ h) (endPointer : m.index 5 = flags+h) (one : m.index 14 = 1) :
    ∃ cost final, Eval (Bounded B) markBest m cost final ∧ cost ≤ 4*h+6 ∧
      final.data = m.data ∧ final.index (flags+best) = 1 ∧
      ∀ j, j ≠ 4 → j ≠ 5 → j ≠ 15 → j ≠ 16 → j ≠ flags+best →
        final.index j = m.index j := by
  have prep := prepareMark_correct m B safe
  have zero : (markPrepared m).index 15 = 0 := by simp [markPrepared, Memory.putIndex]
  have startCount : (markPrepared m).index 16 = best := by simp [markPrepared, Memory.putIndex, chosen]
  have startValue : (markPrepared m).index 4 = h := by simp [markPrepared, Memory.putIndex, size]
  obtain ⟨c1, first, run1, bound1, data1, frame1, _, value1⟩ :=
    Tape.countLoop_correct (P := fun q : ℚ => ratBits q ≤ B) false 4 16 15
      (by decide) (by decide) (by decide) (markPrepared m) prep.safe_end zero
  change Eval (Bounded B) _ _ _ _ at run1
  have remaining : first.index 4 = h-best := by simpa only [Bool.false_eq_true, ↓reduceIte, startCount, startValue] using value1
  have middleEnd : first.index 5 = flags+h := by
    rw [frame1 5 (by decide) (by decide), markPrepared_frame m 5 (by decide) (by decide) (by decide)]
    exact endPointer
  have middleZero : first.index 15 = 0 := by rw [frame1 15 (by decide) (by decide), zero]
  obtain ⟨c2, second, run2, bound2, data2, frame2, _, value2⟩ :=
    Tape.countLoop_correct (P := fun q : ℚ => ratBits q ≤ B) false 5 4 15
      (by decide) (by decide) (by decide) first run1.safe_end middleZero
  change Eval (Bounded B) _ _ _ _ at run2
  have destination : second.index 5 = flags+best := by
    simp only [Bool.false_eq_true, ↓reduceIte, remaining, middleEnd] at value2
    omega
  have flagValue : second.index 14 = 1 := by
    rw [frame2 14 (by decide) (by decide), frame1 14 (by decide) (by decide),
      markPrepared_frame m 14 (by decide) (by decide) (by decide)]
    exact one
  let final := second.putIndex (flags+best) 1
  have stored : Eval (Bounded B) (.op (.addrStore 5 14)) second 1 final := by
    apply Eval.op run2.safe_end (run2.safe_end.putIndex _ _)
    intro pc
    simp only [execInstr, Memory.atPC, destination, flagValue]
    rfl
  refine ⟨3+(c1+(c2+1)), final, prep.seq (run1.seq (run2.seq stored)), ?_, ?_, ?_, ?_⟩
  · rw [startCount] at bound1
    rw [remaining] at bound2
    omega
  · change second.data = m.data
    exact data2.trans data1
  · simp only [final, Memory.putIndex, Function.update_self]
  · intro j four five fifteen sixteen different
    change Function.update second.index (flags+best) 1 j = m.index j
    rw [Function.update_of_ne different, frame2 j five four, frame1 j four sixteen]
    exact markPrepared_frame m j four fifteen sixteen

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.markBest_correct
