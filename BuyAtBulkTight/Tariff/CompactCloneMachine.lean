import BuyAtBulkTight.Tariff.ClonePolynomialTime
import BuyAtBulkTight.Tariff.CompactCloneFlow

/-! The actual uniform transport program computes the compact clone-flow
coordinates used by the tariff rounding proof. Vertex enumerations describe the
finite input representation; the parent map is serialized and read by the
program, rather than supplied as a machine oracle. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.CompactCloneMachine
open BuyAtBulk
open OAI.Optimization.LinearProgramming RAM
open RationalMachine.CloneTransport

variable {V : Type} [Fintype V] {G : SimpleGraph V} {h N C : ℕ}
variable {J : V → Type}
variable (f : CompactFlow.Solution G h)
variable (q : Fin h → (v : V) → J v → ℚ)
variable (vertices : Fin N ≃ V) (clones : Fin C ≃ Sigma J)

def data : Data where
  commodities := h
  vertices := N
  clones := C
  parent a := vertices.symm (clones a).fst
  proportion i a := q i (clones a).fst (clones a).snd
  flow i a b := f.transport i (vertices a) (vertices b)

theorem value_eq (i : Fin h) (a b : Fin C) :
    (data f q vertices clones).value i a b =
      CompactCloning.transport f q i (clones a) (clones b) := by
  simp only [Data.value, data, CompactCloning.transport, Equiv.apply_symm_apply]

/-- Actual interpreter output, with its compact coordinates identified with
the clone flow in the mathematical feasibility proof. -/
theorem run_produces_transport :
    ∃ final,
      run (data f q vertices clones) = some final ∧ final.output = some 0 ∧
      (∀ i : Fin h, ∀ a b : Fin C,
        final.data ((data f q vertices clones).outputAddress i a b) =
          CompactCloning.transport f q i (clones a) (clones b)) := by
  obtain ⟨final, computed, halted, values, _, _⟩ := run_correct (data f q vertices clones)
  refine ⟨final, computed, halted, ?_⟩
  intro i a b
  exact (values i a b).trans (value_eq f q vertices clones i a b)

/-- The same fixed program works for every graph, compact solution, clone
family and finite numbering. It takes polynomially many rational/address-RAM
instructions independently of the numerical values in the input. -/
theorem polynomial_trace_produces_transport :
    let D := data f q vertices clones
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (start D.addressWords D.scalarWords) steps trace ∧
      steps ≤ 100000000*(h+N+C+1)^12 ∧
      (trace (Fin.last steps)).output = some 0 ∧
      (∀ i : Fin h, ∀ a b : Fin C,
        (trace (Fin.last steps)).data (D.outputAddress i a b) =
          CompactCloning.transport f q i (clones a) (clones b)) ∧
      (∀ i j, ratBits ((trace i).data j) ≤ 3+10*D.inputBits) ∧
      (∀ i j, (trace i).index j ≤
        RationalRAM.programBound program + 72*(h+N+C+1)^3 +
          100000000*(h+N+C+1)^12) := by
  dsimp only
  obtain ⟨steps, trace, computed, cost, halted, values, safe, addresses⟩ :=
    polynomial_canonical_trace (data f q vertices clones)
  refine ⟨steps, trace, computed, cost, halted, ?_, safe, addresses⟩
  intro i a b
  exact (values i a b).trans (value_eq f q vertices clones i a b)

end BuyAtBulkTight.Tariff.CompactCloneMachine

#print axioms BuyAtBulkTight.Tariff.CompactCloneMachine.run_produces_transport
#print axioms BuyAtBulkTight.Tariff.CompactCloneMachine.polynomial_trace_produces_transport
