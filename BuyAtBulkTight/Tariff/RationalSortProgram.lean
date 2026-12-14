import BuyAtBulkTight.Tariff.RationalSortLoop

/-! A single actual rational-RAM sorting program. It writes all sorted
throughput values and preserves every scalar outside its output interval
apart from the two work registers. The comparison count is quadratic and
independent of all rational magnitudes. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

def initializeSort : Block := .seq (.op (.addrCopy 8 13)) (.op (.addrConst 9 0))
def sortInitialized (m : Memory ℚ) : Memory ℚ := (m.putIndex 8 (m.index 13)).putIndex 9 0

theorem initializeSort_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) initializeSort m 2 (sortInitialized m) := by
  have first := indexCopy m safe 8 13
  have second : Eval (Bounded B) (.op (.addrConst 9 0)) _ 1 (sortInitialized m) :=
    .op first.safe_end (first.safe_end.putIndex _ _) (fun _ => rfl)
  exact first.seq second

theorem sortInitialized_frame (m : Memory ℚ) (j : ℕ) (eight : j ≠ 8) (nine : j ≠ 9) :
    (sortInitialized m).index j = m.index j := by
  simp only [sortInitialized, Memory.putIndex, Function.update_of_ne eight, Function.update_of_ne nine]

theorem sortInitialized_invariant {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial : Memory ℚ} (table : SortTable z B source flags out initial) :
    SortLoopInvariant z B flags out initial h (sortInitialized initial) := by
  refine ⟨SortState.initial z, ?_, (initializeSort_correct initial B table.safe).safe_end,
    ?_, ?_, ?_, ?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · simp [SortState.initial, available_complete]
  · intro j low high
    exact sortInitialized_frame initial j (by omega) (by omega)
  · simp [sortInitialized, SortState.initial, Memory.putIndex]
  · simp [sortInitialized, SortState.initial, Memory.putIndex, table.output_header]
  · intro i
    rw [sortInitialized_frame _ _ (by have := table.flags_low; omega)
      (by have := table.flags_low; omega), table.initial_flags]
    rfl
  · intro j within
    have : j < 0 := within
    omega

  · intro j low
    exact sortInitialized_frame initial j (by omega) (by omega)

  · intro j high _
    exact sortInitialized_frame initial j (by omega) (by omega)

def sortBody : Block := .seq initializeSort sortLoop
def sortProgram : Program := sortBody.compile 0 ++ [.halt 0]
def sortBudget (h : ℕ) : ℕ := h*(20*h+17)+4

theorem sortBody_correct {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial : Memory ℚ} (table : SortTable z B source flags out initial) :
    ∃ cost final, Eval (Bounded B) sortBody initial cost final ∧ cost+1 ≤ sortBudget h ∧
      SortLoopInvariant z B flags out initial 0 final := by
  obtain ⟨cost, final, run, bound, inv⟩ := sortLoop_correct table (sortInitialized_invariant table)
  exact ⟨2+cost, final, (initializeSort_correct initial B table.safe).seq run,
    by unfold sortBudget; omega, inv⟩

theorem sortProgram_correct {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial : Memory ℚ} (table : SortTable z B source flags out initial) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace sortProgram (initial.atPC 0) steps trace ∧ steps ≤ sortBudget h ∧
      (trace (Fin.last steps)).output = some 0 ∧
      (∀ j : Fin h, (trace (Fin.last steps)).data (out+j.val) = rationalAt z j.val) ∧
      (∀ j, 2 ≤ j → (j < out ∨ out+h ≤ j) →
        (trace (Fin.last steps)).data j = initial.data j) ∧
      ∀ i, Bounded B (trace i).memory := by
  obtain ⟨cost, final, run, count, inv⟩ := sortBody_correct table
  obtain ⟨values, sources, _⟩ := inv.finished
  obtain ⟨trace, execution, halt, memory, safe⟩ := run.halted_trace (tag := 0)
  refine ⟨cost+1, trace, execution, count, halt, ?_, ?_, safe⟩
  · simpa only [← memory, State.memory] using values
  · simpa only [← memory, State.memory] using sources

def sortCompute (initial : Memory ℚ) : Option (State ℚ) :=
  RationalRAM.runFuel sortProgram (sortBudget (initial.index 10)) (initial.atPC 0)

theorem sortCompute_correct {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial : Memory ℚ} (table : SortTable z B source flags out initial) :
    ∃ final, sortCompute initial = some final ∧ final.output = some 0 ∧
      (∀ j : Fin h, final.data (out+j.val) = rationalAt z j.val) ∧
      (∀ j, 2 ≤ j → (j < out ∨ out+h ≤ j) → final.data j = initial.data j) ∧
      Bounded B final.memory := by
  obtain ⟨steps, trace, run, count, halt, values, sources, safe⟩ := sortProgram_correct table
  refine ⟨trace (Fin.last steps), ?_, halt, values, sources, safe _⟩
  exact RationalRAM.runFuel_of_trace_le run (by simp only [halt, Option.isSome_some])
    (by simpa only [table.size] using count)

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.sortProgram_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.sortCompute_correct
