import BuyAtBulkTight.Tariff.LayerCoordinate

/-! One ordinary layer entry, with the four physical pointer/counter
increments included in the instruction count. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerRow
open OAI.Optimization.LinearProgramming RAM RAM.Block

def advance : Block := .seq (.op (.incr 7 7)) (.seq (.op (.incr 8 8))
  (.seq (.op (.incr 9 9)) (.op (.incr 10 10))))

def advanced (m : Memory ℚ) : Memory ℚ :=
  (((m.putIndex 7 (m.index 7+1)).putIndex 8 (m.index 8+1)).putIndex 9
    (m.index 9+1)).putIndex 10 (m.index 10+1)

theorem advance_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) advance m 4 (advanced m) := by
  have first := increment m safe 7 7
  have second := increment _ first.safe_end 8 8
  have third := increment _ second.safe_end 9 9
  have fourth := increment _ third.safe_end 10 10
  simpa [advance, advanced, Memory.putIndex] using first.seq (second.seq (third.seq fourth))

theorem advanced_index (m : Memory ℚ) (j : ℕ) (inside : 7 ≤ j ∧ j ≤ 10) :
    (advanced m).index j = m.index j+1 := by
  have cases : j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> simp [advanced, Memory.putIndex]

theorem advanced_frame (m : Memory ℚ) (j : ℕ) (outside : j < 7 ∨ 10 < j) :
    (advanced m).index j = m.index j := by
  have n7 : j ≠ 7 := by omega
  have n8 : j ≠ 8 := by omega
  have n9 : j ≠ 9 := by omega
  have n10 : j ≠ 10 := by omega
  simp only [advanced, Memory.putIndex, Function.update_of_ne n7,
    Function.update_of_ne n8, Function.update_of_ne n9, Function.update_of_ne n10]

def step : Block := .seq LayerCoordinate.block advance
def stepped (m : Memory ℚ) : Memory ℚ := advanced (LayerCoordinate.result m)

theorem step_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (9+12*B) m)
    (addresses : ∀ i < 3, 6 ≤ m.index (6+i))
    (bits : ∀ i < 3, ratBits (m.data (m.index (6+i))) ≤ B) :
    ∃ cost, cost ≤ 16 ∧ Eval (Bounded (9+12*B)) step m cost (stepped m) := by
  obtain ⟨cost, count, run⟩ := LayerCoordinate.block_correct m B safe addresses bits
  exact ⟨cost+4, by omega, run.seq (advance_correct _ _ run.safe_end)⟩

theorem stepped_index (m : Memory ℚ) (j : ℕ) (inside : 7 ≤ j ∧ j ≤ 10) :
    (stepped m).index j = m.index j+1 := by
  rw [stepped, advanced_index _ j inside, LayerCoordinate.result_index]

theorem stepped_index_frame (m : Memory ℚ) (j : ℕ) (outside : j < 7 ∨ 10 < j) :
    (stepped m).index j = m.index j := by
  rw [stepped, advanced_frame _ j outside, LayerCoordinate.result_index]

theorem stepped_frame (m : Memory ℚ) (j : ℕ) (low : 6 ≤ j) (different : j ≠ m.index 9) :
    (stepped m).data j = m.data j := LayerCoordinate.result_frame m j low different

theorem stepped_value {h : ℕ} (z : Fin h → ℚ) (i j : Fin h) (m : Memory ℚ)
    (input : m.data (m.index 6) = z i)
    (top : m.data (m.index 7) = rationalAt z j.val)
    (bottom : m.data (m.index 8) = rationalAt z (j.val+1)) :
    (stepped m).data (m.index 9) = RationalCopies.proportion z i (some j) :=
  LayerCoordinate.layer_value z i j m input top bottom

end BuyAtBulkTight.Tariff.RationalMachine.LayerRow

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerRow.step_correct
