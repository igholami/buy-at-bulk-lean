import BuyAtBulkTight.Tariff.GraphCloneSources

/-! A clone node coordinate is produced from the original throughput and
the already-computed copy proportion, with all address work charged. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates
open OAI.Optimization.LinearProgramming RAM RAM.Block GraphLayers

def nodeBlock : Block := .seq (headerBlock .product) (BinaryCoordinate.block .product)
def coordinateBound (V h : ℕ) : ℕ := headerBound (V+h+1)+8

theorem nodeBlock_correct {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ}
    {initial m : Memory ℚ} (sources : Sources z B initial) (stable : Stable V h B initial m)
    (v : Fin V) (i : Fin h) (j : Fin (h+1))
    (current : m.index 0 = v.val) (vertices : m.index 1 = V) (commodities : m.index 2 = h)
    (commodity : m.index 3 = i.val) (copy : m.index 4 = j.val) :
    ∃ cost final, Eval (Bounded (workBits B)) nodeBlock m cost final ∧ cost ≤ coordinateBound V h ∧
      final.data (nodeAddress V h v i j) = RationalCopies.proportion (z v) i (copyAt j)*z v i ∧
      (∀ k, 3 ≤ k → k ≠ nodeAddress V h v i j → final.data k = m.data k) ∧
      (∀ k, k < 5 → final.index k = m.index k) ∧ final.index 9 = m.index 9 := by
  obtain ⟨headerCost, ready, headerRun, count, data, left, right, out, _, nine, low, _⟩ :=
    header_correct .product m (workBits B) V h v i j (V+h+1) stable.safe current vertices commodities
      commodity copy (by have := v.isLt; have := i.isLt; have := j.isLt; omega)
  have leftEq : ready.index 6 = sourceBase h v+i.val := left
  have rightEq : ready.index 7 = copyBase V h v+i.val*(h+1)+j.val := right
  have leftRead : ready.data (ready.index 6) = initial.data (sourceBase h v+i.val) := by
    rw [leftEq, data]
    exact stable.source_frame _ (original_range v i).1 (original_range v i).2
  have rightRead : ready.data (ready.index 7) = initial.data (copyBase V h v+i.val*(h+1)+j.val) := by
    rw [rightEq, data]
    exact stable.source_frame _ (proportion_range v i j).1 (proportion_range v i j).2
  have product := BinaryCoordinate.block_correct .product ready (sourceBits B) headerRun.safe_end
    (by rw [leftEq]; exact (original_range v i).1)
    (by rw [rightEq]; exact (proportion_range v i j).1)
    (by rw [leftRead]; exact sources.safe _) (by rw [rightRead]; exact sources.safe _)
  refine ⟨headerCost+4, BinaryCoordinate.result .product ready, headerRun.seq product,
    by unfold coordinateBound; omega, ?_, ?_, ?_, ?_⟩
  · change (BinaryCoordinate.result .product ready).data (destination .product V h v i j) = _
    rw [← out, BinaryCoordinate.result_output]
    simp only [BinaryCoordinate.value, BinaryCoordinate.Mode.value, leftRead, rightRead,
      sources.originals, sources.proportions, mul_comm]
  · intro k hlow different
    have ne : k ≠ ready.index 8 := by simpa only [out, destination] using different
    exact (BinaryCoordinate.result_frame .product ready k hlow ne).trans (congrFun data k)
  · intro k hlow
    rw [BinaryCoordinate.result_index]
    exact low k hlow
  · rw [BinaryCoordinate.result_index]
    exact nine

end BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates.nodeBlock_correct
