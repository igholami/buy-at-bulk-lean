import BuyAtBulkTight.Tariff.CloneTransportProgram
import BuyAtBulkTight.Tariff.PlacedTransportInitialize

/-! One uniform rational-RAM program constructs the entire compact cloned
transport tensor. All loops, address calculations, parent-map reads, scalar
loads, multiplications, stores, and the final halt are charged. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def body : Block := .seq initializeBlock
  (.branch (.addrLT 4 10) (.loop (.addrLT 6 15) step) .skip)

def program : Program := body.compile 0 ++ [.halt 0]

/-- Relocating the arrays changes only data in the dimension/base registers;
the executed finite program is exactly the original transport program. -/
theorem program_eq_original : program = CloneTransport.program := rfl

def instructionBound (D : Data) : ℕ :=
  D.entries*(CloneAddresses.instructionBound D.addressBound+15)+8

theorem body_correct (D : Data) (B : ℕ) (initial : Memory ℚ) (encoding : Encoding D B initial) :
    ∃ cost final, Eval (Bounded (3+10*B)) body initial cost final ∧
      cost+1 ≤ instructionBound D ∧ Stable D B initial final ∧
      ∀ i : Fin D.commodities, ∀ a b : Fin D.clones,
        final.data (D.outputAddress i a b) = D.value i a b := by
  have start := initialize_correct initial (3+10*B) encoding.safe
  have stable := initialized_stable encoding
  have count : (initialized initial).index 10 = D.clones :=
    (initialized_frame initial 10 (by decide)).trans encoding.clones
  have zeros := initialized_zero initial
  by_cases positive : 0 < D.clones
  · let I := Invariant D B initial
    have stop (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 6 15).test s = false := by
      have h := (inv.stable.parameters 15 (by decide) (by decide)).trans encoding.commodities
      simp only [Cond.test, inv.finished, h, lt_self_iff_false, decide_false]
    have active (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) : (Cond.addrLT 6 15).test s = true := by
      have h := (inv.stable.parameters 15 (by decide) (by decide)).trans encoding.commodities
      simpa only [Cond.test, h, decide_eq_true_eq] using inv.active
    have each (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
        ∃ cost final, Eval (Bounded (3+10*B)) step s cost final ∧
          cost ≤ CloneAddresses.instructionBound D.addressBound+13 ∧ I n final := inv.step encoding
    obtain ⟨cost, final, loop, bound, inv⟩ := Tape.loop_down (.addrLT 6 15) step I
      (CloneAddresses.instructionBound D.addressBound+13) (fun _ inv => inv.stable.safe)
      stop active each D.entries (initialized initial) (initialized_invariant encoding positive)
    have branch : (Cond.addrLT 4 10).test (initialized initial) = true := by
      simp only [Cond.test, zeros.1, count, positive, decide_true]
    refine ⟨4+(1+cost+1), final, start.seq (.branchTrue branch loop), ?_, inv.stable, ?_⟩
    · unfold instructionBound
      have mul : (2+(CloneAddresses.instructionBound D.addressBound+13))*D.entries =
          D.entries*(CloneAddresses.instructionBound D.addressBound+15) := by ring
      rw [mul] at bound
      omega
    · intro i a b
      apply inv.written i a b
      have total : position D final = D.entries := by simpa using inv.remaining_eq
      rw [total]
      exact pair_lt (pair_lt i.isLt a.isLt) b.isLt
  · have empty : D.clones = 0 := by omega
    have branch : (Cond.addrLT 4 10).test (initialized initial) = false := by
      simp only [Cond.test, zeros.1, count, empty, lt_self_iff_false, decide_false]
    refine ⟨5, initialized initial, start.seq (.branchFalse branch (.skip stable.safe)), ?_, stable, ?_⟩
    · simp [instructionBound, Data.entries, empty]
    · intro _ a _
      have := a.isLt
      omega

theorem program_correct (D : Data) (B : ℕ) (initial : Memory ℚ) (encoding : Encoding D B initial) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (initial.atPC 0) steps trace ∧ steps ≤ instructionBound D ∧
      (trace (Fin.last steps)).output = some 0 ∧
      (∀ i : Fin D.commodities, ∀ a b : Fin D.clones,
        (trace (Fin.last steps)).data (D.outputAddress i a b) = D.value i a b) ∧
      (∀ j, 3 ≤ j → j < D.outputStart →
        (trace (Fin.last steps)).data j = initial.data j) ∧
      (∀ i, Bounded (3+10*B) (trace i).memory) := by
  obtain ⟨cost, final, run, bound, stable, values⟩ := body_correct D B initial encoding
  obtain ⟨trace, steps, halt, memory, safe⟩ := run.halted_trace (tag := 0)
  refine ⟨cost+1, trace, steps, bound, halt, ?_, ?_, safe⟩
  · simpa only [← memory, State.memory] using values
  · simpa only [← memory, State.memory] using stable.sources

/-- The actual executable interpreter for the fixed transport program.
The bound is the explicit polynomial expression proved above. -/
def compute (D : Data) (initial : Memory ℚ) : Option (State ℚ) :=
  RationalRAM.runFuel program (instructionBound D) (initial.atPC 0)

theorem compute_correct (D : Data) (B : ℕ) (initial : Memory ℚ) (encoding : Encoding D B initial) :
    ∃ final, compute D initial = some final ∧ final.output = some 0 ∧
      (∀ i : Fin D.commodities, ∀ a b : Fin D.clones,
        final.data (D.outputAddress i a b) = D.value i a b) ∧
      (∀ j, 3 ≤ j → j < D.outputStart → final.data j = initial.data j) ∧
      Bounded (3+10*B) final.memory := by
  obtain ⟨steps, trace, run, cost, halt, values, sources, safe⟩ := program_correct D B initial encoding
  exact ⟨trace (Fin.last steps), RationalRAM.runFuel_of_trace_le run
      (by simp only [halt, Option.isSome_some]) cost,
    halt, values, sources, safe _⟩

end BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport

#print axioms BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport.program_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport.compute_correct
