import BuyAtBulkTight.Tariff.CompactMenuGraphReverse
import BuyAtBulkTight.Tariff.RationalLPEncoding
import BuyAtBulkTight.Tariff.RationalRAMBounds

/-! Decode the actual halted RAM state into the compact menu variables.
The coordinate and original-graph guarantees refer to that state, and the
interpreter returns it within the supplied, verified instruction bound. -/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphCompactMenu
open BuyAtBulk OAI.Optimization.LinearProgramming
open scoped BigOperators

variable (D : GraphData) {A : Fin D.resourceCount → Type} [∀ a, Fintype (A a)]
variable (default : (a : Fin D.resourceCount) → A a)
variable (buying rental : (a : Fin D.resourceCount) → A a → ℚ)

def programProblem := CompactMenu.linearProblem (data D) (Options D A)
  (nodePrice D default buying) (nodePrice D default rental)

variable {m d : ℕ}
variable (rows : Fin m ≃ CompactMenu.ConstraintIndex D.requestCount (Options D A))
variable (columns : Fin d ≃ CompactMenu.VariableIndex D.requestCount (Options D A))

def optimizerInput : List ℚ :=
  RationalLPEncoding.input (programProblem D default buying rental) rows columns

def returnedCoordinates (s : RAM.State ℚ) : CompactMenu.Coordinate D.requestCount (Options D A) :=
  RationalLPEncoding.decode columns (readVector s 0 d)

theorem returnedCoordinates_optimal (seed : GlobalMenuSolution D.toInstance A)
    (s : RAM.State ℚ)
    (output : OptimizationOutput
      (RationalLPEncoding.matrix (programProblem D default buying rental) rows columns)
      (RationalLPEncoding.bound (programProblem D default buying rental) rows)
      (RationalLPEncoding.objective (programProblem D default buying rental) columns) s) :
    s.output = some 1 ∧
      (programProblem D default buying rental).Feasible (returnedCoordinates D columns s) ∧
      ∀ other, (programProblem D default buying rental).Feasible other →
        (programProblem D default buying rental).objective (returnedCoordinates D columns s) ≤
          (programProblem D default buying rental).objective other := by
  exact RationalLPEncoding.optimization_output_minimum (programProblem D default buying rental)
    rows columns (CompactMenu.linearProblem_in_cube (data D) _ _)
    (compactFromGlobal D seed).coordinates ((compactFromGlobal D seed).coordinates_feasible _ _) s output

/-- The original-graph optimum is the projection of the coordinates read
from the actual final machine memory. -/
theorem returnedCoordinates_global (rental_nonneg : ∀ a option, 0 ≤ rental a option)
    (seed : GlobalMenuSolution D.toInstance A) (s : RAM.State ℚ)
    (output : OptimizationOutput
      (RationalLPEncoding.matrix (programProblem D default buying rental) rows columns)
      (RationalLPEncoding.bound (programProblem D default buying rental) rows)
      (RationalLPEncoding.objective (programProblem D default buying rental) columns) s) :
    ∃ feasible : (programProblem D default buying rental).Feasible (returnedCoordinates D columns s),
      ∀ other : GlobalMenuSolution D.toInstance A,
        (compactToGlobal D default (CompactMenu.ofCoordinates (data D)
          (nodePrice D default buying) (nodePrice D default rental)
          (returnedCoordinates D columns s) feasible)).cost buying rental ≤ other.cost buying rental := by
  obtain ⟨_, feasible, minimum⟩ := returnedCoordinates_optimal D default buying rental rows columns seed s output
  exact ⟨feasible, optimal_coordinates_global D default buying rental rental_nonneg
    (returnedCoordinates D columns s) feasible minimum⟩

/-- A verified optimizer trace yields the value returned by the ordinary
fuel interpreter, with bounds for all scalar and address registers retained.
No path optimum is selected to replace the returned coordinate vector. -/
theorem optimizer_trace_result (rental_nonneg : ∀ a option, 0 ≤ rental a option)
    (seed : GlobalMenuSolution D.toInstance A) (p : RAM.Program) (k budget bits : ℕ)
    (t : Fin (k + 1) → RAM.State ℚ)
    (trace : RAM.Trace p (RAM.start [m, d] (optimizerInput D default buying rental rows columns)) k t)
    (timeBound : k ≤ budget) (scalarBound : ∀ i, RAM.scalarBound bits (t i))
    (output : OptimizationOutput
      (RationalLPEncoding.matrix (programProblem D default buying rental) rows columns)
      (RationalLPEncoding.bound (programProblem D default buying rental) rows)
      (RationalLPEncoding.objective (programProblem D default buying rental) columns) (t (Fin.last k))) :
    RationalRAM.runFuel p budget (RAM.start [m, d] (optimizerInput D default buying rental rows columns)) =
        some (t (Fin.last k)) ∧
      (t (Fin.last k)).output = some 1 ∧
      (∀ i, RAM.scalarBound bits (t i)) ∧
      (∀ i j, (t i).index j ≤ RationalRAM.programBound p + m + d + budget) ∧
      ∃ feasible : (programProblem D default buying rental).Feasible
          (returnedCoordinates D columns (t (Fin.last k))),
        ∀ other : GlobalMenuSolution D.toInstance A,
          (compactToGlobal D default (CompactMenu.ofCoordinates (data D)
            (nodePrice D default buying) (nodePrice D default rental)
            (returnedCoordinates D columns (t (Fin.last k))) feasible)).cost buying rental ≤
              other.cost buying rental := by
  have optimum := returnedCoordinates_optimal D default buying rental rows columns seed _ output
  refine ⟨RationalRAM.runFuel_of_trace_le trace (by simp [optimum.1]) timeBound,
    optimum.1, scalarBound, ?_, ?_⟩
  · intro i j
    exact (RationalRAM.input_trace_index trace i j).trans (Nat.add_le_add_left timeBound _)
  · exact returnedCoordinates_global D default buying rental rows columns rental_nonneg seed _ output

end BuyAtBulkTight.Tariff.GraphCompactMenu

#print axioms BuyAtBulkTight.Tariff.GraphCompactMenu.optimizer_trace_result
