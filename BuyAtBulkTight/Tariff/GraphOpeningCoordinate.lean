import BuyAtBulkTight.Tariff.GraphNodeCoordinate

/-! Actual opening-coordinate production, including the zero-opening dummy
copy. Ordinary openings are differences of consecutive stored endpoints. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates
open OAI.Optimization.LinearProgramming RAM RAM.Block GraphLayers

def zeroOpening : Block := .seq (.op (.const 2 0)) (.op (.store 8 2))
def zeroOpeningResult (m : Memory ℚ) : Memory ℚ := (m.putData 2 0).putData (m.index 8) 0

def openingTail : Block := .branch (.addrLT 5 4) (BinaryCoordinate.block .difference) zeroOpening
def openingBlock : Block := .seq (headerBlock .difference) openingTail

theorem openingBlock_correct {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ}
    {initial m : Memory ℚ} (sources : Sources z B initial) (stable : Stable V h B initial m)
    (v : Fin V) (j : Fin (h+1))
    (current : m.index 0 = v.val) (vertices : m.index 1 = V) (commodities : m.index 2 = h)
    (commodity : m.index 3 = 0) (copy : m.index 4 = j.val) :
    ∃ cost final, Eval (Bounded (workBits B)) openingBlock m cost final ∧ cost ≤ coordinateBound V h ∧
      final.data (openingAddress V h v j) = RationalCopies.width (z v) (copyAt j) ∧
      (∀ k, 3 ≤ k → k ≠ openingAddress V h v j → final.data k = m.data k) ∧
      (∀ k, k < 5 → final.index k = m.index k) ∧ final.index 9 = m.index 9 := by
  obtain ⟨headerCost, ready, headerRun, count, data, left, right, out, zero, nine, low, _⟩ :=
    header_correct .difference m (workBits B) V h v 0 j (V+h+1) stable.safe current vertices
      commodities commodity copy (by have := v.isLt; have := j.isLt; omega)
  have readyCopy : ready.index 4 = j.val := (low 4 (by decide)).trans copy
  have outEq : ready.index 8 = openingAddress V h v j := out
  have tail : ∃ tailCost final, Eval (Bounded (workBits B)) openingTail ready tailCost final ∧ tailCost ≤ 6 ∧
      final.data (ready.index 8) = RationalCopies.width (z v) (copyAt j) ∧
      (∀ k, 3 ≤ k → k ≠ ready.index 8 → final.data k = ready.data k) ∧ final.index = ready.index := by
    by_cases positive : 0 < j.val
    · have test : (Cond.addrLT 5 4).test ready = true := by
        simp only [Cond.test, zero, readyCopy, positive, decide_true]
      have upper : j.val-1 ≤ h := by have := j.isLt; omega
      have lower : j.val ≤ h := by have := j.isLt; omega
      have leftEq : ready.index 6 = sortedBase V h v+(j.val-1) := left
      have rightEq : ready.index 7 = sortedBase V h v+j.val := right
      have readLeft : ready.data (ready.index 6) = initial.data (sortedBase V h v+(j.val-1)) := by
        rw [leftEq, data]
        exact stable.source_frame _ (endpoint_range v _ upper).1 (endpoint_range v _ upper).2
      have readRight : ready.data (ready.index 7) = initial.data (sortedBase V h v+j.val) := by
        rw [rightEq, data]
        exact stable.source_frame _ (endpoint_range v _ lower).1 (endpoint_range v _ lower).2
      have binary := BinaryCoordinate.block_correct .difference ready (sourceBits B) headerRun.safe_end
        (by rw [leftEq]; exact (endpoint_range v _ upper).1)
        (by rw [rightEq]; exact (endpoint_range v _ lower).1)
        (by rw [readLeft]; exact sources.safe _) (by rw [readRight]; exact sources.safe _)
      refine ⟨6, BinaryCoordinate.result .difference ready, Eval.branchTrue test binary, le_rfl,
        ?_, BinaryCoordinate.result_frame .difference ready, BinaryCoordinate.result_index .difference ready⟩
      rw [BinaryCoordinate.result_output]
      simp only [BinaryCoordinate.value, BinaryCoordinate.Mode.value, readLeft, readRight,
        sources.endpoints v _ upper, sources.endpoints v _ lower, copyAt,
        show ¬j.val = 0 by omega, ↓reduceDIte, RationalCopies.width, rationalWidth,
        show j.val-1+1 = j.val by omega]
    · have jzero : j.val = 0 := by omega
      have test : (Cond.addrLT 5 4).test ready = false := by
        simp only [Cond.test, zero, readyCopy, jzero, lt_self_iff_false, decide_false]
      have clear := LayerKernel.constant ready (workBits B) 2 headerRun.safe_end (by unfold workBits; omega)
      have write := store _ clear.safe_end 8 2
      have reset : Eval (Bounded (workBits B)) zeroOpening ready 2 (zeroOpeningResult ready) := by
        simpa only [zeroOpening, zeroOpeningResult, Memory.putData, Function.update_self] using clear.seq write
      refine ⟨3, zeroOpeningResult ready, Eval.branchFalse test reset, by decide, ?_, ?_, rfl⟩
      · simp only [zeroOpeningResult, Memory.putData, Function.update_self, copyAt_none j jzero,
          RationalCopies.width]
      · intro k low different
        have n2 : k ≠ 2 := by omega
        simp only [zeroOpeningResult, Memory.putData, Function.update_of_ne different, Function.update_of_ne n2]
  obtain ⟨tailCost, final, tailRun, tailCount, output, frame, indices⟩ := tail
  refine ⟨headerCost+tailCost, final, headerRun.seq tailRun,
    by unfold coordinateBound; omega, ?_, ?_, ?_, ?_⟩
  · simpa only [outEq] using output
  · intro k hlow different
    exact (frame k hlow (by simpa only [outEq] using different)).trans (congrFun data k)
  · intro k hlow
    rw [indices]
    exact low k hlow
  · rw [indices]
    exact nine

end BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates.openingBlock_correct
