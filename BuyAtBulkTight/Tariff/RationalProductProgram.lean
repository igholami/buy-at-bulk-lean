import BuyAtBulkTight.Tariff.RationalProductArray
import BuyAtBulkTight.Tariff.RationalRAMBounds

/-! The product-array block compiled to one fixed instruction program,
including its halt instruction. The executable interpreter returns the same
values as the machine trace. Both scalar and address bounds are explicit. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def productProgram : Program := productArray.compile 0 ++ [.halt 0]

theorem productProgram_length : productProgram.length = 16 := by decide

theorem productProgram_literals : RationalRAM.programBound productProgram = 15 := by decide

theorem productProgram_trace (initial : Memory ℚ) (base out count B : ℕ)
    (table : ProductTable initial base out count B) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace productProgram (initial.atPC 0) steps trace ∧
      steps ≤ 15*count+2 ∧
      (trace (Fin.last steps)).output = some 0 ∧
      ProductInvariant initial base out count B 0 (trace (Fin.last steps)).memory ∧
      (∀ i, Bounded (3+10*B) (trace i).memory) := by
  obtain ⟨cost, final, run, bound, inv⟩ := productArray_correct initial base out count B table
  obtain ⟨trace, steps, halt, memory, safe⟩ := run.halted_trace (tag := 0)
  refine ⟨cost+1, trace, steps, by omega, halt, ?_, safe⟩
  simpa only [memory] using inv

theorem productProgram_addresses {initial : Memory ℚ} {steps A : ℕ}
    {trace : Fin (steps+1) → State ℚ}
    (run : Trace productProgram (initial.atPC 0) steps trace)
    (bounded : ∀ j, initial.index j ≤ A) :
    ∀ i j, (trace i).index j ≤ max 15 A + steps := by
  have first : RationalRAM.IndexBound (max 15 A) (initial.atPC 0) := by
    intro j
    exact (bounded j).trans (Nat.le_max_right _ _)
  have literal : RationalRAM.programBound productProgram ≤ max 15 A := by
    rw [productProgram_literals]
    exact Nat.le_max_left _ _
  have all := RationalRAM.trace_index run first literal
  intro i j
  exact (all i j).trans (by have := i.isLt; omega)

/-- Execute the single fixed program with its proved instruction budget. -/
def computeProductArray (count : ℕ) (initial : Memory ℚ) : Option (State ℚ) :=
  RationalRAM.runFuel productProgram (15*count+2) (initial.atPC 0)

theorem computeProductArray_correct (initial : Memory ℚ) (base out count B : ℕ)
    (table : ProductTable initial base out count B) :
    ∃ final, computeProductArray count initial = some final ∧
      final.output = some 0 ∧
      (∀ k < count, final.data (out+k) = tableValue initial base k) ∧
      (∀ j, 3 ≤ j → j < out → final.data j = initial.data j) ∧
      Bounded (3+10*B) final.memory := by
  obtain ⟨steps, trace, run, cost, halt, inv, safe⟩ :=
    productProgram_trace initial base out count B table
  have computed := RationalRAM.runFuel_of_trace_le run
    (by simp only [halt, Option.isSome_some]) cost
  exact ⟨trace (Fin.last steps), computed, halt,
    by simpa only [Nat.sub_zero, State.memory] using inv.output_values,
    inv.source_frame, safe _⟩

end BuyAtBulkTight.Tariff.RationalMachine

#print axioms BuyAtBulkTight.Tariff.RationalMachine.productProgram_trace
#print axioms BuyAtBulkTight.Tariff.RationalMachine.computeProductArray_correct
