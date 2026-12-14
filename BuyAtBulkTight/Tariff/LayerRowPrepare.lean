import BuyAtBulkTight.Tariff.LayerDummy
import BuyAtBulkTight.Tariff.LayerRowLoop

/-! Write the row's dummy coordinate and initialize its ordinary-layer
scan. The sorted-array pointer is read from header thirteen. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerArray
open OAI.Optimization.LinearProgramming RAM RAM.Block

def pointers : Block := .seq (.op (.incr 9 9)) (.seq (.op (.addrCopy 7 13))
  (.seq (.op (.incr 8 7)) (.op (.addrConst 10 0))))

def pointed (m : Memory ℚ) : Memory ℚ :=
  (((m.putIndex 9 (m.index 9+1)).putIndex 7 (m.index 13)).putIndex 8
    (m.index 13+1)).putIndex 10 0

theorem pointers_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) pointers m 4 (pointed m) := by
  have first := increment m safe 9 9
  have second := indexCopy _ first.safe_end 7 13
  have third := increment _ second.safe_end 8 7
  have fourth := Tape.eval_constI (P := fun q : ℚ => ratBits q ≤ B) _ third.safe_end 10 0
  simpa [pointers, pointed, Memory.putIndex] using first.seq (second.seq (third.seq fourth))

def prepare : Block := .seq LayerDummy.block pointers
def prepared (m : Memory ℚ) : Memory ℚ := pointed (LayerDummy.result m)

theorem prepare_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (9+12*B) m) :
    ∃ cost, cost ≤ 11 ∧ Eval (Bounded (9+12*B)) prepare m cost (prepared m) := by
  obtain ⟨cost, count, run⟩ := LayerDummy.block_correct m B safe
  exact ⟨cost+4, by omega, run.seq (pointers_correct _ _ run.safe_end)⟩

theorem prepared_seven (m : Memory ℚ) : (prepared m).index 7 = m.index 13 := by
  simp only [prepared, pointed, Memory.putIndex, LayerDummy.result_index,
    Function.update_self, Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
    Function.update_of_ne (by decide : (7 : ℕ) ≠ 8)]

theorem prepared_eight (m : Memory ℚ) : (prepared m).index 8 = m.index 13+1 := by
  simp only [prepared, pointed, Memory.putIndex, LayerDummy.result_index,
    Function.update_self, Function.update_of_ne (by decide : (8 : ℕ) ≠ 10)]

theorem prepared_nine (m : Memory ℚ) : (prepared m).index 9 = m.index 9+1 := by
  simp only [prepared, pointed, Memory.putIndex, LayerDummy.result_index,
    Function.update_self, Function.update_of_ne (by decide : (9 : ℕ) ≠ 10),
    Function.update_of_ne (by decide : (9 : ℕ) ≠ 8),
    Function.update_of_ne (by decide : (9 : ℕ) ≠ 7)]

theorem prepared_ten (m : Memory ℚ) : (prepared m).index 10 = 0 := by
  simp only [prepared, pointed, Memory.putIndex, Function.update_self]

theorem prepared_index_frame (m : Memory ℚ) (j : ℕ) (outside : j < 7 ∨ 10 < j) :
    (prepared m).index j = m.index j := by
  have n7 : j ≠ 7 := by omega
  have n8 : j ≠ 8 := by omega
  have n9 : j ≠ 9 := by omega
  have n10 : j ≠ 10 := by omega
  simp only [prepared, pointed, Memory.putIndex, LayerDummy.result_index,
    Function.update_of_ne n7, Function.update_of_ne n8,
    Function.update_of_ne n9, Function.update_of_ne n10]

theorem prepared_frame (m : Memory ℚ) (j : ℕ) (low : 6 ≤ j) (different : j ≠ m.index 9) :
    (prepared m).data j = m.data j := LayerDummy.result_frame m j low different

theorem prepared_dummy {h : ℕ} (z : Fin h → ℚ) (i : Fin h) (m : Memory ℚ)
    (input : m.data (m.index 6) = z i) :
    (prepared m).data (m.index 9) = RationalCopies.proportion z i none :=
  LayerDummy.dummy_value z i m input

end BuyAtBulkTight.Tariff.RationalMachine.LayerArray

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerArray.prepare_correct
