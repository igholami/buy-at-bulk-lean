import BuyAtBulkTight.Tariff.LayerCoordinate

/-! The zero-throughput dummy coordinate is produced by ordinary load,
comparison, constant, and store instructions. Its value is exactly one
when the original throughput is nonpositive, and exactly zero otherwise. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerDummy
open OAI.Optimization.LinearProgramming RAM RAM.Block

def setup : Block := .seq (.op (.load 0 6))
  (.seq (.op (.const 3 0)) (.op (.const 5 0)))

def prepared (m : Memory ℚ) : Memory ℚ :=
  ((m.putData 0 (m.data (m.index 6))).putData 3 0).putData 5 0

def branch : Block := .branch (.scalarLT 3 0) .skip (.op (.const 5 1))

def chosen (m : Memory ℚ) : Memory ℚ :=
  if 0 < m.data (m.index 6) then prepared m else (prepared m).putData 5 1

def value (m : Memory ℚ) : ℚ := if 0 < m.data (m.index 6) then 0 else 1

def block : Block := .seq setup (.seq branch (.op (.store 9 5)))

def result (m : Memory ℚ) : Memory ℚ := (chosen m).putData (m.index 9) (value m)

theorem setup_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (9+12*B) m) :
    Eval (Bounded (9+12*B)) setup m 3 (prepared m) := by
  have first := load m safe 0 6
  have second := LayerKernel.constant _ _ 3 first.safe_end (by omega)
  have third := LayerKernel.constant _ _ 5 second.safe_end (by omega)
  exact first.seq (second.seq third)

theorem chosen_value (m : Memory ℚ) : (chosen m).data 5 = value m := by
  unfold chosen value
  split_ifs <;> simp [prepared, Memory.putData]

theorem chosen_index (m : Memory ℚ) : (chosen m).index = m.index := by
  unfold chosen
  split_ifs <;> rfl

theorem block_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (9+12*B) m) :
    ∃ cost, cost ≤ 7 ∧ Eval (Bounded (9+12*B)) block m cost (result m) := by
  have start := setup_correct m B safe
  have read : (prepared m).data 0 = m.data (m.index 6) := by simp [prepared, Memory.putData]
  have zero : (prepared m).data 3 = 0 := by simp [prepared, Memory.putData]
  have branch_run : ∃ cost, cost ≤ 3 ∧
      Eval (Bounded (9+12*B)) branch (prepared m) cost (chosen m) := by
    by_cases positive : 0 < m.data (m.index 6)
    · have test : (Cond.scalarLT 3 0).test (prepared m) = true := by
        simp only [Cond.test, read, zero, positive, decide_true]
      refine ⟨2, by decide, ?_⟩
      simpa only [branch, chosen, positive, ↓reduceIte] using
        Eval.branchTrue (b := .op (.const 5 1)) test (.skip start.safe_end)
    · have test : (Cond.scalarLT 3 0).test (prepared m) = false := by
        simp only [Cond.test, read, zero, positive, decide_false]
      have one : ratBits (1 : ℚ) ≤ 9+12*B :=
        (by decide : ratBits (1 : ℚ) ≤ 9).trans (by omega)
      have write : Eval (Bounded (9+12*B)) (.op (.const 5 1)) (prepared m) 1
          ((prepared m).putData 5 1) :=
        .op start.safe_end (start.safe_end.putData _ _ one) (fun _ => rfl)
      refine ⟨2, by decide, ?_⟩
      simpa only [branch, chosen, positive, ↓reduceIte] using Eval.branchFalse (a := .skip) test write
  obtain ⟨cost, bound, run⟩ := branch_run
  have write := store _ run.safe_end 9 5
  refine ⟨3+(cost+1), by omega, ?_⟩
  simpa only [block, chosen_index, chosen_value, result] using start.seq (run.seq write)

theorem result_output (m : Memory ℚ) : (result m).data (m.index 9) = value m := by
  simp only [result, Memory.putData, Function.update_self]

theorem result_index (m : Memory ℚ) : (result m).index = m.index := chosen_index m

theorem result_frame (m : Memory ℚ) (j : ℕ) (low : 6 ≤ j) (different : j ≠ m.index 9) :
    (result m).data j = m.data j := by
  have n0 : j ≠ 0 := by omega
  have n3 : j ≠ 3 := by omega
  have n5 : j ≠ 5 := by omega
  unfold result chosen
  split_ifs <;> simp only [prepared, Memory.putData, Function.update_of_ne different,
    Function.update_of_ne n0, Function.update_of_ne n3, Function.update_of_ne n5]

theorem dummy_value {h : ℕ} (z : Fin h → ℚ) (i : Fin h) (m : Memory ℚ)
    (input : m.data (m.index 6) = z i) :
    (result m).data (m.index 9) = RationalCopies.proportion z i none := by
  rw [result_output, RationalCopies.proportion_dummy]
  simp only [value, input]

end BuyAtBulkTight.Tariff.RationalMachine.LayerDummy

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerDummy.block_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerDummy.dummy_value
