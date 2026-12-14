import BuyAtBulkTight.Solver.OneRequestExecutionRecovery

set_option autoImplicit false

/-!
# The integral-call interface, independent of the one-request composition

This small foundation separates the result-producing method from the
two-call construction. A proved machine implementation can import this
interface and the finite-network encoding without importing the graph
oracle that will subsequently call it.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution

/-- A certified result-producing operation. The elementary instantiation
below is supplied by a proved existence theorem, not an additional axiom. -/
abbrev IntegralMethod :=
  ∀ {V A : Type} [Fintype V] [Fintype A] (N : FiniteNetwork V A),
    (∃ f : A → ℝ, N.Feasible f) → N.IntegralFlowResult

def provedIntegralMethod : IntegralMethod :=
  fun N feasible => N.selectedIntegralResult feasible

/-- Count one invocation of the result-producing interface. -/
def invokeIntegral (method : IntegralMethod) {V A : Type} [Fintype V] [Fintype A]
    (N : FiniteNetwork V A) (feasible : ∃ f : A → ℝ, N.Feasible f) :
    StateM ℕ N.IntegralFlowResult :=
  fun calls => (method N feasible, calls + 1)

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution
