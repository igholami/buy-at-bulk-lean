import BuyAtBulkTight.Tariff.RationalMachineOps

/-! Generate the proportion-array pointers from the actual sorting headers.
The scalar output base is sortedBase+h+1; its addition is implemented by a
counted increment loop, rather than assumed as an input address. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerHeaders
open OAI.Optimization.LinearProgramming RAM RAM.Block

def setupBlock : Block := .seq (.op (.addrCopy 6 11)) (.seq (.op (.addrCopy 11 10))
  (.seq (.op (.addrCopy 9 13)) (.seq (.op (.addrCopy 7 11)) (.op (.addrConst 5 0)))))

def prefixed (m : Memory ℚ) : Memory ℚ :=
  ((((m.putIndex 6 (m.index 11)).putIndex 11 (m.index 10)).putIndex 9
    (m.index 13)).putIndex 7 (m.index 10)).putIndex 5 0

theorem prefix_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) setupBlock m 5 (prefixed m) := by
  have first := indexCopy m safe 6 11
  have second := indexCopy _ first.safe_end 11 10
  have third := indexCopy _ second.safe_end 9 13
  have fourth := indexCopy _ third.safe_end 7 11
  have fifth := Tape.eval_constI (P := fun q : ℚ => ratBits q ≤ B) _ fourth.safe_end 5 0
  simpa [setupBlock, prefixed, Memory.putIndex] using first.seq (second.seq (third.seq (fourth.seq fifth)))

def block : Block := .seq setupBlock (.seq (Tape.countLoop true 9 7 5) (.op (.incr 9 9)))

theorem block_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    ∃ cost final, Eval (Bounded B) block m cost final ∧ cost ≤ 7+4*m.index 10 ∧
      final.data = m.data ∧ final.index 6 = m.index 11 ∧
      final.index 11 = m.index 10 ∧ final.index 13 = m.index 13 ∧
      final.index 9 = m.index 13+m.index 10+1 ∧
      ∀ j, 32 ≤ j → final.index j = m.index j := by
  have start := prefix_correct m B safe
  have zero : (prefixed m).index 5 = 0 := by simp [prefixed, Memory.putIndex]
  obtain ⟨count, middle, run, bound, data, frame, _, output⟩ :=
    Tape.countLoop_correct (P := fun q : ℚ => ratBits q ≤ B) true 9 7 5
      (by decide) (by decide) (by decide) (prefixed m) start.safe_end zero
  have last := increment middle run.safe_end 9 9
  have output_eq : middle.index 9 = m.index 13+m.index 10 := by
    simpa [prefixed, Memory.putIndex] using output
  refine ⟨5+(count+1), middle.putIndex 9 (middle.index 9+1), start.seq (run.seq last),
    ?_, data, ?_, ?_, ?_, ?_, ?_⟩
  · have counter : (prefixed m).index 7 = m.index 10 := by simp [prefixed, Memory.putIndex]
    rw [counter] at bound
    omega
  · rw [show (middle.putIndex 9 (middle.index 9+1)).index 6 = middle.index 6 by
      simp [Memory.putIndex], frame 6 (by decide) (by decide)]
    simp [prefixed, Memory.putIndex]
  · rw [show (middle.putIndex 9 (middle.index 9+1)).index 11 = middle.index 11 by
      simp [Memory.putIndex], frame 11 (by decide) (by decide)]
    simp [prefixed, Memory.putIndex]
  · rw [show (middle.putIndex 9 (middle.index 9+1)).index 13 = middle.index 13 by
      simp [Memory.putIndex], frame 13 (by decide) (by decide)]
    simp [prefixed, Memory.putIndex]
  · change middle.index 9+1 = m.index 13+m.index 10+1
    rw [output_eq]
  · intro j low
    have n5 : j ≠ 5 := by omega
    have n6 : j ≠ 6 := by omega
    have n7 : j ≠ 7 := by omega
    have n9 : j ≠ 9 := by omega
    have n11 : j ≠ 11 := by omega
    rw [show (middle.putIndex 9 (middle.index 9+1)).index j = middle.index j from
      Function.update_of_ne n9 _ _, frame j n9 n7]
    simp only [prefixed, Memory.putIndex, Function.update_of_ne n5, Function.update_of_ne n6,
      Function.update_of_ne n7, Function.update_of_ne n9, Function.update_of_ne n11]

end BuyAtBulkTight.Tariff.RationalMachine.LayerHeaders

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerHeaders.block_correct
