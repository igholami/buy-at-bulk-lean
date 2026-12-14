import BuyAtBulkTight.Tariff.LayerArrayStep
import BuyAtBulkTight.Tariff.RationalRAMBounds

/-! One fixed rational-RAM program writes every copy proportion, including
all zero-throughput dummy entries, in a quadratic number of instructions. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerArray
open OAI.Optimization.LinearProgramming RAM RAM.Block

def initBlock : Block := .op (.addrConst 15 0)
def initialized (m : Memory ℚ) : Memory ℚ := m.putIndex 15 0

theorem initialize_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) initBlock m 1 (initialized m) :=
  .op safe (safe.putIndex _ _) (fun _ => rfl)

theorem initialized_invariant {h : ℕ} {z : Fin h → ℚ} {B source sorted out : ℕ}
    {initial : Memory ℚ} (table : Table z B source sorted out initial) :
    Invariant z B source sorted out initial h (initialized initial) := by
  refine ⟨table.safe, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl, ?_⟩
  · simpa [initialized, Memory.putIndex] using table.source_pointer
  · simpa [initialized, Memory.putIndex] using table.output_pointer
  · simp [initialized, Memory.putIndex]
  · simpa [initialized, Memory.putIndex] using table.size
  · simpa [initialized, Memory.putIndex] using table.sorted_header
  · intro j low
    exact Function.update_of_ne (by omega : j ≠ 15) _ _
  · intro i within
    have : i.val < 0 := by simpa only [Nat.sub_self] using within
    omega

def loop : Block := .loop (.addrLT 15 11) row

theorem loop_correct {h : ℕ} {z : Fin h → ℚ} {B source sorted out : ℕ}
    {initial : Memory ℚ} (table : Table z B source sorted out initial) :
    ∃ cost final, Eval (Bounded (9+12*B)) loop (initialized initial) cost final ∧
      cost ≤ h*(18*h+16)+1 ∧ Invariant z B source sorted out initial 0 final := by
  let I := Invariant z B source sorted out initial
  have zero (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 15 11).test s = false := by
    simp only [Cond.test, inv.counter, inv.size, Nat.sub_zero, lt_self_iff_false, decide_false]
  have positive (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      (Cond.addrLT 15 11).test s = true := by
    have less : s.index 15 < s.index 11 := by
      rw [inv.counter, inv.size]
      have := inv.remaining_le
      omega
    simpa only [Cond.test, decide_eq_true_eq] using less
  have body (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      ∃ cost final, Eval (Bounded (9+12*B)) row s cost final ∧ cost ≤ 18*h+14 ∧ I n final :=
    inv.next table
  obtain ⟨cost, final, run, count, finish⟩ := Tape.loop_down (.addrLT 15 11) row I (18*h+14)
    (fun _ inv => inv.safe) zero positive body h (initialized initial) (initialized_invariant table)
  refine ⟨cost, final, run, ?_, finish⟩
  have equal : (2+(18*h+14))*h = h*(18*h+16) := by ring
  rw [equal] at count
  omega

def body : Block := .seq initBlock loop
def program : Program := body.compile 0 ++ [.halt 0]
def instructionBound (h : ℕ) : ℕ := h*(18*h+16)+3

theorem body_correct {h : ℕ} {z : Fin h → ℚ} {B source sorted out : ℕ}
    {initial : Memory ℚ} (table : Table z B source sorted out initial) :
    ∃ cost final, Eval (Bounded (9+12*B)) body initial cost final ∧
      cost+1 ≤ instructionBound h ∧ Invariant z B source sorted out initial 0 final := by
  obtain ⟨cost, final, run, count, finish⟩ := loop_correct table
  exact ⟨1+cost, final, (initialize_correct initial _ table.safe).seq run,
    by unfold instructionBound; omega, finish⟩

theorem instructionBound_quadratic (h : ℕ) : instructionBound h ≤ 40*(h+1)^2 := by
  unfold instructionBound
  nlinarith

theorem program_correct {h : ℕ} {z : Fin h → ℚ} {B source sorted out : ℕ}
    {initial : Memory ℚ} (table : Table z B source sorted out initial) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (initial.atPC 0) steps trace ∧ steps ≤ instructionBound h ∧
      (trace (Fin.last steps)).output = some 0 ∧
      (∀ i : Fin h, ∀ j : Option (Fin h),
        (trace (Fin.last steps)).data (out+i.val*(h+1)+copyOffset j) =
          RationalCopies.proportion z i j) ∧
      (∀ j, 6 ≤ j → (j < out ∨ out+h*(h+1) ≤ j) →
        (trace (Fin.last steps)).data j = initial.data j) ∧
      ∀ t, Bounded (9+12*B) (trace t).memory := by
  obtain ⟨cost, final, run, count, inv⟩ := body_correct table
  obtain ⟨trace, execution, halt, memory, safe⟩ := run.halted_trace (tag := 0)
  refine ⟨cost+1, trace, execution, count, halt, ?_, ?_, safe⟩
  · intro i j
    have value := inv.output i (by simpa only [Nat.sub_zero] using i.isLt) j
    simpa only [← memory, State.memory] using value
  · simpa only [← memory, State.memory] using inv.data_frame

def compute (initial : Memory ℚ) : Option (State ℚ) :=
  RationalRAM.runFuel program (instructionBound (initial.index 11)) (initial.atPC 0)

theorem compute_correct {h : ℕ} {z : Fin h → ℚ} {B source sorted out : ℕ}
    {initial : Memory ℚ} (table : Table z B source sorted out initial) :
    ∃ final, compute initial = some final ∧ final.output = some 0 ∧
      (∀ i : Fin h, ∀ j : Option (Fin h), final.data (out+i.val*(h+1)+copyOffset j) =
        RationalCopies.proportion z i j) ∧
      (∀ j, 6 ≤ j → (j < out ∨ out+h*(h+1) ≤ j) → final.data j = initial.data j) ∧
      Bounded (9+12*B) final.memory := by
  obtain ⟨steps, trace, run, count, halt, values, frame, safe⟩ := program_correct table
  refine ⟨trace (Fin.last steps), ?_, halt, values, frame, safe _⟩
  exact RationalRAM.runFuel_of_trace_le run (by simp only [halt, Option.isSome_some])
    (by simpa only [table.size] using count)

end BuyAtBulkTight.Tariff.RationalMachine.LayerArray

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerArray.program_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerArray.compute_correct
