import BuyAtBulkTight.Solver.ExecutableFinNetworkEncoding
import BuyAtBulkTight.Solver.ExecutableMinCostFlow

set_option autoImplicit false

/-!
# MCF executions on the explicit native-index encoding

This adapter uses the solver's fixed program on the direct ordered encoding
of a `Fin n`/`Fin m` network. Its integral result is parsed from that same
execution's output at the same numeric arc indices. It provides the native
representation needed for the auxiliary recovery call; neither its input nor
its result invokes `Fintype.equivFin`.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableFinMinCostFlow

open WordRAM MinCostFlow ExecutableMinCostFlow ExecutableFinNetworkEncoding

variable (solver : ExecutableMinCostFlow.Solver) {n m : ℕ}
  (N : FiniteNetwork (Fin n) (Fin m)) (coins : ℕ → Bool)

structure Answer where
  output : List ℕ
  cost : ℕ
  execution : RunsTo (wordSize solver.wordConstant (toInstance N).encode)
    solver.program (toInstance N).encode coins output cost
  correct : (toInstance N).IsCorrectAnswer output
  time_bound : (cost : ℝ) ≤ timeBound solver.timeConstant solver.exponent (toInstance N)

theorem exists_answer : Nonempty (Answer solver N coins) := by
  obtain ⟨output, cost, execution, correct, bound⟩ :=
    solver.executions (toInstance N) (valid N) coins
  exact ⟨⟨output, cost, execution, correct, bound⟩⟩

def answer : Answer solver N coins := Classical.choice (exists_answer solver N coins)

def result (feasible : ∃ flow, N.Feasible flow) : N.IntegralFlowResult :=
  ⟨decodedFlow N (answer solver N coins).output,
    decodedFlow_optimal N feasible _ (answer solver N coins).correct⟩

/-- The stored vector is parsed at its native numeric arc index. -/
theorem result_native_index (feasible : ∃ flow, N.Feasible flow) (e : Fin m) :
    (result solver N coins feasible).flow e =
      ((ExecutableNetworkEncoding.decodeAnswer (toInstance N) (answer solver N coins).output).getD
        (fun _ => 0)) ⟨e.val, by rw [toInstance_m]; exact e.isLt⟩ := rfl

theorem result_output (feasible : ∃ flow, N.Feasible flow) :
    (answer solver N coins).output = 1 :: (List.finRange (toInstance N).m).flatMap
      (fun e => encodeInt (toInstance N).limbWidth
        (encodeFlow N (result solver N coins feasible).flow e)) :=
  decodedFlow_encoding N feasible _ (answer solver N coins).correct

end BuyAtBulkTight.Solver.ExecutableFinMinCostFlow

#print axioms BuyAtBulkTight.Solver.ExecutableFinMinCostFlow.result
