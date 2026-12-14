import BuyAtBulkTight.Tariff.LayerScalarKernel

/-! Load an original throughput and two consecutive sorted endpoints from
their actual cells, compute the guarded copy proportion, and store it.
The input pointers are registers six through eight; register nine is the
destination. All scalar cells at addresses at least six, other than that
destination, are preserved. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerCoordinate
open OAI.Optimization.LinearProgramming RAM RAM.Block

def loads : Block := .seq (.op (.load 0 6))
  (.seq (.op (.load 1 7)) (.op (.load 2 8)))

def loaded (m : Memory ℚ) : Memory ℚ :=
  ((m.putData 0 (m.data (m.index 6))).putData 1 (m.data (m.index 7))).putData 2
    (m.data (m.index 8))

theorem loaded_value (m : Memory ℚ) (i : ℕ) (small : i < 3) :
    (loaded m).data i = m.data (m.index (6+i)) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> simp [loaded, Memory.putData]

theorem loaded_frame (m : Memory ℚ) (j : ℕ) (low : 3 ≤ j) :
    (loaded m).data j = m.data j := by
  have n0 : j ≠ 0 := by omega
  have n1 : j ≠ 1 := by omega
  have n2 : j ≠ 2 := by omega
  simp only [loaded, Memory.putData, Function.update_of_ne n0,
    Function.update_of_ne n1, Function.update_of_ne n2]

theorem loads_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m)
    (addresses : ∀ i < 3, 6 ≤ m.index (6+i)) :
    Eval (Bounded B) loads m 3 (loaded m) := by
  let first := m.putData 0 (m.data (m.index 6))
  let second := first.putData 1 (m.data (m.index 7))
  have step1 := load m safe 0 6
  have read1 : first.data (first.index 7) = m.data (m.index 7) := by
    have different : m.index 7 ≠ 0 := by
      have : 6 ≤ m.index 7 := addresses 1 (by decide)
      omega
    simp only [first, Memory.putData, Function.update_of_ne different]
  have step2 : Eval (Bounded B) (.op (.load 1 7)) first 1 second := by
    simpa only [read1] using load first step1.safe_end 1 7
  have read2 : second.data (second.index 8) = m.data (m.index 8) := by
    have n0 : m.index 8 ≠ 0 := by
      have : 6 ≤ m.index 8 := addresses 2 (by decide)
      omega
    have n1 : m.index 8 ≠ 1 := by
      have : 6 ≤ m.index 8 := addresses 2 (by decide)
      omega
    simp only [second, first, Memory.putData, Function.update_of_ne n0,
      Function.update_of_ne n1]
  have step3 : Eval (Bounded B) (.op (.load 2 8)) second 1 (loaded m) := by
    simpa only [read2, loaded, first, second] using load second step2.safe_end 2 8
  exact step1.seq (step2.seq step3)

def block : Block := .seq loads (.seq LayerKernel.block (.op (.store 9 5)))

def value (m : Memory ℚ) : ℚ := LayerKernel.value (loaded m)

def result (m : Memory ℚ) : Memory ℚ :=
  (LayerKernel.result (loaded m)).putData (m.index 9) (value m)

theorem block_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (9+12*B) m)
    (addresses : ∀ i < 3, 6 ≤ m.index (6+i))
    (bits : ∀ i < 3, ratBits (m.data (m.index (6+i))) ≤ B) :
    ∃ cost, cost ≤ 12 ∧ Eval (Bounded (9+12*B)) block m cost (result m) := by
  have reads := loads_correct m (9+12*B) safe addresses
  obtain ⟨cost, bound, kernel⟩ := LayerKernel.block_correct (loaded m) B reads.safe_end
    (fun i small => by rw [loaded_value m i small]; exact bits i small)
  have write := store _ kernel.safe_end 9 5
  have pointer : (LayerKernel.result (loaded m)).index 9 = m.index 9 := by
    rw [LayerKernel.result_index]
    rfl
  refine ⟨3+(cost+1), by omega, ?_⟩
  simpa only [block, pointer, LayerKernel.result_value, value, result] using reads.seq (kernel.seq write)

theorem result_output (m : Memory ℚ) : (result m).data (m.index 9) = value m := by
  simp only [result, Memory.putData, Function.update_self]

theorem result_index (m : Memory ℚ) : (result m).index = m.index := by
  change (LayerKernel.result (loaded m)).index = m.index
  rw [LayerKernel.result_index]
  rfl

theorem result_frame (m : Memory ℚ) (j : ℕ) (low : 6 ≤ j) (different : j ≠ m.index 9) :
    (result m).data j = m.data j := by
  unfold result
  rw [show ((LayerKernel.result (loaded m)).putData (m.index 9) (value m)).data j =
      (LayerKernel.result (loaded m)).data j from Function.update_of_ne different _ _]
  exact (LayerKernel.result_frame _ j (Or.inr low)).trans (loaded_frame m j (by omega))

theorem layer_value {h : ℕ} (z : Fin h → ℚ) (i j : Fin h) (m : Memory ℚ)
    (input : m.data (m.index 6) = z i)
    (top : m.data (m.index 7) = rationalAt z j.val)
    (bottom : m.data (m.index 8) = rationalAt z (j.val+1)) :
    (result m).data (m.index 9) = RationalCopies.proportion z i (some j) := by
  rw [result_output]
  change LayerKernel.value (loaded m) = _
  rw [← LayerKernel.result_value]
  exact LayerKernel.layer_value z i j _
    ((loaded_value m 0 (by decide)).trans input)
    ((loaded_value m 1 (by decide)).trans top)
    ((loaded_value m 2 (by decide)).trans bottom)

end BuyAtBulkTight.Tariff.RationalMachine.LayerCoordinate

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerCoordinate.block_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerCoordinate.layer_value
