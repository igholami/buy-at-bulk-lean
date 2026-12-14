import BuyAtBulkTight.Tariff.RationalMachineOps
import BuyAtBulkTight.Tariff.RationalLayerThreshold

/-! Actual guarded arithmetic for a throughput-layer coordinate. The program
uses three input scalars and writes the layer usage and copy proportion. It
never divides by zero, and executes at most eight ordinary instructions. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerKernel
open OAI.Optimization.LinearProgramming RAM RAM.Block

def active : Block := .seq (.op (.sub 4 1 2)) (.op (.div 5 4 0))

def activeResult (m : Memory ℚ) : Memory ℚ :=
  (m.putData 4 (m.data 1-m.data 2)).putData 5 ((m.data 1-m.data 2)/m.data 0)

def clear : Block := .seq (.op (.const 3 0))
  (.seq (.op (.const 4 0)) (.op (.const 5 0)))

def cleared (m : Memory ℚ) : Memory ℚ :=
  ((m.putData 3 0).putData 4 0).putData 5 0

def block : Block := .seq clear
  (.branch (.scalarLT 3 0) (.branch (.scalarLT 0 1) .skip active) .skip)

def value (m : Memory ℚ) : ℚ :=
  if 0 < m.data 0 then if m.data 0 < m.data 1 then 0
    else (m.data 1-m.data 2)/m.data 0 else 0

def result (m : Memory ℚ) : Memory ℚ :=
  if 0 < m.data 0 then
    if m.data 0 < m.data 1 then cleared m else activeResult (cleared m)
  else cleared m

theorem quotient_bits (a b z : ℚ) (B : ℕ)
    (ha : ratBits a ≤ B) (hb : ratBits b ≤ B) (hz : ratBits z ≤ B) :
    ratBits ((a-b)/z) ≤ 9+12*B := by
  have width := PrimalDual.ratBits_sub_le a b
  have quotient := PrimalDual.ratBits_normalized_le z (a-b)
  rw [div_eq_mul_inv, mul_comm]
  omega

theorem constant (m : Memory ℚ) (B dst : ℕ) (safe : Bounded B m)
    (zero : 3 ≤ B) :
    Eval (Bounded B) (.op (.const dst 0)) m 1 (m.putData dst 0) :=
  .op safe (safe.putData _ _ (by simpa only [show ratBits (0 : ℚ) = 3 by decide] using zero))
    (fun _ => rfl)

theorem clear_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (9+12*B) m) :
    Eval (Bounded (9+12*B)) clear m 3 (cleared m) := by
  have first := constant m (9+12*B) 3 safe (by omega)
  have second := constant _ (9+12*B) 4 first.safe_end (by omega)
  have third := constant _ (9+12*B) 5 second.safe_end (by omega)
  exact first.seq (second.seq third)

theorem cleared_input (m : Memory ℚ) (j : ℕ) (low : j < 3) :
    (cleared m).data j = m.data j := by
  have n3 : j ≠ 3 := by omega
  have n4 : j ≠ 4 := by omega
  have n5 : j ≠ 5 := by omega
  simp only [cleared, Memory.putData, Function.update_of_ne n5,
    Function.update_of_ne n4, Function.update_of_ne n3]

theorem active_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (9+12*B) m)
    (bits : ∀ j < 3, ratBits (m.data j) ≤ B) (positive : 0 < m.data 0) :
    Eval (Bounded (9+12*B)) active m 2 (activeResult m) := by
  let first := m.putData 4 (m.data 1-m.data 2)
  have width : ratBits (m.data 1-m.data 2) ≤ 9+12*B := by
    have b1 := bits 1 (by decide)
    have b2 := bits 2 (by decide)
    have bound := PrimalDual.ratBits_sub_le (m.data 1) (m.data 2)
    omega
  have subtraction : Eval (Bounded (9+12*B)) (.op (.sub 4 1 2)) m 1 first :=
    .op safe (safe.putData _ _ width) (fun _ => rfl)
  have numerator : first.data 4 = m.data 1-m.data 2 := by simp [first, Memory.putData]
  have denominator : first.data 0 = m.data 0 := by simp [first, Memory.putData]
  have quotient : ratBits (first.data 4 / first.data 0) ≤ 9+12*B := by
    rw [numerator, denominator]
    exact quotient_bits _ _ _ B (bits 1 (by decide)) (bits 2 (by decide)) (bits 0 (by decide))
  have division := divide first subtraction.safe_end 5 4 0
    (by rw [denominator]; exact ne_of_gt positive) quotient
  have both := subtraction.seq division
  simpa only [active, activeResult, first, numerator, denominator] using both

theorem block_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (9+12*B) m)
    (bits : ∀ j < 3, ratBits (m.data j) ≤ B) :
    ∃ cost, cost ≤ 8 ∧ Eval (Bounded (9+12*B)) block m cost (result m) := by
  have start := clear_correct m B safe
  have zero : (cleared m).data 3 = 0 := by simp [cleared, Memory.putData]
  have input0 := cleared_input m 0 (by decide)
  have input1 := cleared_input m 1 (by decide)
  by_cases positive : 0 < m.data 0
  · have test : (Cond.scalarLT 3 0).test (cleared m) = true := by
      simp only [Cond.test, zero, input0, positive, decide_true]
    by_cases below : m.data 0 < m.data 1
    · have inside : (Cond.scalarLT 0 1).test (cleared m) = true := by
        simp only [Cond.test, input0, input1, below, decide_true]
      have branch := Eval.branchTrue (b := .skip) test (Eval.branchTrue (b := active) inside (.skip start.safe_end))
      refine ⟨7, by decide, ?_⟩
      simpa only [block, result, positive, below, ↓reduceIte] using start.seq branch
    · have inside : (Cond.scalarLT 0 1).test (cleared m) = false := by
        simp only [Cond.test, input0, input1, below, decide_false]
      have work := active_correct (cleared m) B start.safe_end
        (fun j low => by rw [cleared_input m j low]; exact bits j low)
        (by rw [input0]; exact positive)
      have branch := Eval.branchTrue (b := .skip) test (Eval.branchFalse (a := .skip) inside work)
      refine ⟨8, by decide, ?_⟩
      simpa only [block, result, positive, below, ↓reduceIte] using start.seq branch
  · have test : (Cond.scalarLT 3 0).test (cleared m) = false := by
      simp only [Cond.test, zero, input0, positive, decide_false]
    have branch := Eval.branchFalse (a := .branch (.scalarLT 0 1) .skip active) test (.skip start.safe_end)
    refine ⟨4, by decide, ?_⟩
    simpa only [block, result, positive, ↓reduceIte] using start.seq branch

theorem result_value (m : Memory ℚ) : (result m).data 5 = value m := by
  unfold result value
  split_ifs <;> simp [cleared, activeResult, Memory.putData]

theorem result_index (m : Memory ℚ) : (result m).index = m.index := by
  unfold result
  split_ifs <;> rfl

theorem result_frame (m : Memory ℚ) (j : ℕ) (outside : j < 3 ∨ 6 ≤ j) :
    (result m).data j = m.data j := by
  have n3 : j ≠ 3 := by omega
  have n4 : j ≠ 4 := by omega
  have n5 : j ≠ 5 := by omega
  unfold result
  split_ifs <;> simp only [cleared, activeResult, Memory.putData,
    Function.update_of_ne n5, Function.update_of_ne n4, Function.update_of_ne n3]

theorem layer_value {h : ℕ} (z : Fin h → ℚ) (i j : Fin h) (m : Memory ℚ)
    (input : m.data 0 = z i) (top : m.data 1 = rationalAt z j.val)
    (bottom : m.data 2 = rationalAt z (j.val+1)) :
    (result m).data 5 = RationalCopies.proportion z i (some j) := by
  rw [result_value, RationalCopies.proportion_threshold]
  unfold value
  rw [input, top, bottom]
  by_cases positive : 0 < z i <;> simp only [positive, ↓reduceIte]
  by_cases threshold : z i < rationalAt z j.val
  · simp only [threshold, if_pos, not_le.mpr threshold, if_false]
  · simp only [threshold, if_false, le_of_not_gt threshold, if_true]

end BuyAtBulkTight.Tariff.RationalMachine.LayerKernel

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerKernel.block_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerKernel.layer_value
