import BuyAtBulkTight.Tariff.RationalMaxLoop
import BuyAtBulkTight.Tariff.RationalRAMBounds

/-! One fixed rational-RAM program for an entire filtered maximum scan.
The compiled loop charges every comparison, flag read, scalar load, register
copy, pointer increment, guard and backward jump. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

def initializeBlock : Block := .seq (.op (.addrCopy 4 11))
  (.seq (.op (.addrCopy 5 12)) (.seq (.op (.addrCopy 6 10))
    (.seq (.op (.addrConst 7 0)) (.op (.const 0 0)))))

def initialized (m : Memory ℚ) : Memory ℚ :=
  ((((m.putIndex 4 (m.index 11)).putIndex 5 (m.index 12)).putIndex 6 (m.index 10)).putIndex 7 0).putData 0 0

theorem initialize_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) (zero : 3 ≤ B) :
    Eval (Bounded B) initializeBlock m 5 (initialized m) := by
  have first := indexCopy m safe 4 11
  have second := indexCopy _ first.safe_end 5 12
  have third := indexCopy _ second.safe_end 6 10
  have fourth : Eval (Bounded B) (.op (.addrConst 7 0)) _ 1
      ((((m.putIndex 4 (m.index 11)).putIndex 5 (m.index 12)).putIndex 6 (m.index 10)).putIndex 7 0) :=
    .op third.safe_end (third.safe_end.putIndex _ _) (fun _ => rfl)
  have fifth : Eval (Bounded B) (.op (.const 0 0)) _ 1 (initialized m) :=
    .op fourth.safe_end
      (fourth.safe_end.putData _ _ (by simpa only [show ratBits (0 : ℚ) = 3 by decide] using zero))
      (fun _ => rfl)
  exact first.seq (second.seq (third.seq (fourth.seq fifth)))

theorem initialized_frame (m : Memory ℚ) (j : ℕ)
    (outside : j < 3 ∨ (7 < j ∧ j ≠ 16)) : (initialized m).index j = m.index j := by
  have four : j ≠ 4 := by omega
  have five : j ≠ 5 := by omega
  have six : j ≠ 6 := by omega
  have seven : j ≠ 7 := by omega
  simp only [initialized, Memory.putIndex, Memory.putData, Function.update_of_ne four,
    Function.update_of_ne five, Function.update_of_ne six, Function.update_of_ne seven]

theorem initialized_invariant {h : ℕ} {z : Fin h → ℚ} {used : Fin h → Bool}
    {B source flags : ℕ} {m : Memory ℚ} (table : ScanTable z used B source flags m) :
    ScanInvariant z used B source flags m h (initialized m) := by
  refine ⟨(initialize_correct m B table.safe table.zero_bits).safe_end,
    le_rfl, ?_, ?_, ?_, ?_, ?_, initialized_frame m, ?_⟩
  · simpa [initialized, Memory.putData, Memory.putIndex] using table.source_header
  · simpa [initialized, Memory.putData, Memory.putIndex] using table.flags_header
  · simp [initialized, Memory.putData, Memory.putIndex]
  · simp [initialized, Memory.putData, Memory.putIndex, selected_zero, bestCode, table.size]
  · simp [initialized, Memory.putData, Memory.putIndex, selected_zero, bestValue]
  · intro j low
    simp only [initialized, Memory.putData, Memory.putIndex, Function.update_of_ne (show j ≠ 0 by omega)]

def body : Block := .seq initializeBlock scanLoop
def program : Program := body.compile 0 ++ [.halt 0]

theorem body_correct {h : ℕ} {z : Fin h → ℚ} {used : Fin h → Bool}
    {B source flags : ℕ} {m : Memory ℚ} (table : ScanTable z used B source flags m) :
    ∃ cost final, Eval (Bounded B) body m cost final ∧ cost ≤ 16*h+6 ∧
      ScanInvariant z used B source flags m 0 final := by
  obtain ⟨cost, final, run, count, inv⟩ := scanLoop_correct table (initialized_invariant table)
  exact ⟨5+cost, final, (initialize_correct m B table.safe table.zero_bits).seq run,
    by omega, inv⟩

theorem program_correct {h : ℕ} {z : Fin h → ℚ} {used : Fin h → Bool}
    {B source flags : ℕ} {m : Memory ℚ} (table : ScanTable z used B source flags m) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (m.atPC 0) steps trace ∧ steps ≤ 16*h+7 ∧
      (trace (Fin.last steps)).output = some 0 ∧
      (trace (Fin.last steps)).index 6 = bestCode (selected z used h) ∧
      (trace (Fin.last steps)).data 0 = bestValue z (selected z used h) ∧
      (∀ j, 2 ≤ j → (trace (Fin.last steps)).data j = m.data j) ∧
      (∀ j, j < 3 ∨ (7 < j ∧ j ≠ 16) → (trace (Fin.last steps)).index j = m.index j) ∧
      ∀ i, Bounded B (trace i).memory := by
  obtain ⟨cost, final, run, bound, inv⟩ := body_correct table
  obtain ⟨trace, execution, halt, memory, safe⟩ := run.halted_trace (tag := 0)
  refine ⟨cost+1, trace, execution, by omega, halt, ?_, ?_, ?_, ?_, safe⟩
  · simpa only [← memory, State.memory, Nat.sub_zero] using inv.code
  · simpa only [← memory, State.memory, Nat.sub_zero] using inv.value
  · simpa only [← memory, State.memory] using inv.data_frame
  · simpa only [← memory, State.memory] using inv.index_frame

def compute (m : Memory ℚ) : Option (State ℚ) :=
  RationalRAM.runFuel program (16*m.index 10+7) (m.atPC 0)

theorem compute_correct {h : ℕ} {z : Fin h → ℚ} {used : Fin h → Bool}
    {B source flags : ℕ} {m : Memory ℚ} (table : ScanTable z used B source flags m) :
    ∃ final, compute m = some final ∧ final.output = some 0 ∧
      final.index 6 = bestCode (selected z used h) ∧
      final.data 0 = bestValue z (selected z used h) := by
  obtain ⟨steps, trace, run, count, halt, code, value, _, _, _⟩ := program_correct table
  refine ⟨trace (Fin.last steps), ?_, halt, code, value⟩
  exact RationalRAM.runFuel_of_trace_le run (by simp only [halt, Option.isSome_some])
    (by simpa only [table.size] using count)

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.program_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.compute_correct
