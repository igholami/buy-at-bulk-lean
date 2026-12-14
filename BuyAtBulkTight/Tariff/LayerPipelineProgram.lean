import BuyAtBulkTight.Tariff.LayerPipelineSort
import BuyAtBulkTight.Tariff.LayerArrayHeaders
import BuyAtBulkTight.Tariff.LayerArrayProgram
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.EvalWeaken

/-! Complete actual computation of all copy proportions directly from the
original throughput tape. Sorting, pointer generation, guarded divisions,
and zero-throughput dummy entries share one memory and one fixed program. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline
open OAI.Optimization.LinearProgramming RAM RAM.Block

def outputBase (h : ℕ) : ℕ := 6+h+h+1
def body : Block := .seq MaxScan.sortBody (.seq LayerHeaders.block LayerArray.body)
def program : Program := body.compile 0 ++ [.halt 0]
def instructionBound (h : ℕ) : ℕ := MaxScan.sortBudget h+7+4*h+LayerArray.instructionBound h

theorem body_correct {h : ℕ} (z : Fin h → ℚ) :
    ∃ cost final, Eval (Bounded (9+12*inputBits z)) body (memory z) cost final ∧
      cost+1 ≤ instructionBound h ∧
      (∀ i : Fin h, ∀ j : Option (Fin h),
        final.data (outputBase h+i.val*(h+1)+LayerArray.copyOffset j) =
          RationalCopies.proportion z i j) ∧
      ∀ i : Fin h, final.data (6+i.val) = z i := by
  obtain ⟨sortCost, sorted, sortRun, sortCount, size, source, sortedBase, values, endpoints⟩ :=
    sorted_body z
  obtain ⟨headerCost, ready, headerRun, headerCount, data, sourcePtr, sizePtr, sortedPtr, outPtr, _⟩ :=
    LayerHeaders.block_correct sorted (inputBits z) sortRun.safe_end
  have table : LayerArray.Table z (inputBits z) 6 (6+h) (outputBase h) ready := by
    refine ⟨by decide, le_rfl, by unfold outputBase; omega,
      sourcePtr.trans source, ?_, sizePtr.trans size, sortedPtr.trans sortedBase,
      ?_, ?_, ?_, ?_, headerRun.safe_end.mono (by omega)⟩
    · simpa only [sortedBase, size, outputBase] using outPtr
    · intro i
      exact (congrFun data _).trans (values i)
    · intro k within
      exact (congrFun data _).trans (endpoints k within)
    · intro i
      rw [data, values i]
      exact value_bits z i
    · intro k within
      rw [data, endpoints k within]
      exact sorted_bits z k
  obtain ⟨arrayCost, final, arrayRun, arrayCount, inv⟩ := LayerArray.body_correct table
  have sortRun' := sortRun.weaken (fun _ safe => safe.mono (show inputBits z ≤ 9+12*inputBits z by omega))
  have headerRun' := headerRun.weaken (fun _ safe => safe.mono (show inputBits z ≤ 9+12*inputBits z by omega))
  refine ⟨sortCost+(headerCost+arrayCost), final, sortRun'.seq (headerRun'.seq arrayRun),
    ?_, ?_, ?_⟩
  · rw [size] at headerCount
    unfold instructionBound
    omega
  · intro i j
    exact inv.output i (by simpa only [Nat.sub_zero] using i.isLt) j
  · intro i
    exact (inv.data_frame _ (by omega) (Or.inl (by unfold outputBase; have := i.isLt; omega))).trans
      (table.original i)

theorem instructionBound_quadratic (h : ℕ) : instructionBound h ≤ 100*(h+1)^2 := by
  unfold instructionBound MaxScan.sortBudget LayerArray.instructionBound
  nlinarith

theorem program_correct {h : ℕ} (z : Fin h → ℚ) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (start (addressWords h) (scalarWords z)) steps trace ∧
      steps ≤ instructionBound h ∧ (trace (Fin.last steps)).output = some 0 ∧
      (∀ i : Fin h, ∀ j : Option (Fin h),
        (trace (Fin.last steps)).data (outputBase h+i.val*(h+1)+LayerArray.copyOffset j) =
          RationalCopies.proportion z i j) ∧
      (∀ i : Fin h, (trace (Fin.last steps)).data (6+i.val) = z i) ∧
      (∀ t j, ratBits ((trace t).data j) ≤ 9+12*inputBits z) ∧
      (∀ t j, (trace t).index j ≤ RationalRAM.programBound program+h+32+instructionBound h) := by
  obtain ⟨cost, final, run, count, values, original⟩ := body_correct z
  obtain ⟨trace, execution, halt, mem, safe⟩ := run.halted_trace (tag := 0)
  have initial : RationalRAM.IndexBound (max (RationalRAM.programBound program) (h+32))
      ((memory z).atPC 0) := by
    intro j
    exact (memory_indices z j).trans (Nat.le_max_right _ _)
  have indices := RationalRAM.trace_index execution initial (Nat.le_max_left _ _)
  refine ⟨cost+1, trace, execution, count, halt, ?_, ?_, safe, ?_⟩
  · simpa only [← mem, State.memory] using values
  · simpa only [← mem, State.memory] using original
  · intro t j
    have maximum : max (RationalRAM.programBound program) (h+32) ≤
        RationalRAM.programBound program+h+32 := by omega
    exact (indices t j).trans (by have := t.isLt; omega)

def run {h : ℕ} (z : Fin h → ℚ) : Option (State ℚ) :=
  RationalRAM.runFuel program (instructionBound h) (start (addressWords h) (scalarWords z))

theorem run_correct {h : ℕ} (z : Fin h → ℚ) :
    ∃ final, run z = some final ∧ final.output = some 0 ∧
      (∀ i : Fin h, ∀ j : Option (Fin h),
        final.data (outputBase h+i.val*(h+1)+LayerArray.copyOffset j) =
          RationalCopies.proportion z i j) ∧
      (∀ i : Fin h, final.data (6+i.val) = z i) ∧
      Bounded (9+12*inputBits z) final.memory := by
  obtain ⟨steps, trace, checked, count, halt, values, original, safe, _⟩ := program_correct z
  exact ⟨trace (Fin.last steps), RationalRAM.runFuel_of_trace_le checked
    (by simp only [halt, Option.isSome_some]) count, halt, values, original, safe _⟩

end BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline.program_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline.run_correct
