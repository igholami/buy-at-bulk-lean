import BuyAtBulkTight.Solver.ExecutableMinCostFlowArray
import BuyAtBulkTight.Solver.OneRequestExecutionNative

set_option autoImplicit false

/-!
# The identified first perturbed machine result

The value is decoded from the actual execution on `N.perturbed U`. The
unperturbed and perturbed encodings use the same arc numbering. This is the
representation identity needed to pass the compact output array directly
to the residual graph builder.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableFirstResult

open WordRAM MinCostFlow ExecutableMinCostFlow

variable {V A : Type} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (U : ℕ)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (feasible : ∃ f : A → ℝ, N.Feasible f)

def result : (N.perturbed U).IntegralFlowResult := solver.integralMethod coins (N.perturbed U) feasible

theorem feasible_result : N.Feasible (fun a => ((result N U solver coins feasible).flow a : ℝ)) :=
  (result N U solver coins feasible).optimal.1

theorem output_exact :
    (solver.execution (N.perturbed U) coins).output =
      1 :: (List.finRange (N.perturbed U).toInstance.m).flatMap
        (fun e => encodeInt (N.perturbed U).toInstance.limbWidth
          ((N.perturbed U).encodeFlow (result N U solver coins feasible).flow e)) :=
  solver.integralMethod_output (N.perturbed U) coins feasible

omit solver coins feasible in
theorem flow_values_perturbed (flow : A → ℤ) :
    ExecutableOutputFlow.flowValues N flow = ExecutableOutputFlow.flowValues (N.perturbed U) flow := by
  unfold ExecutableOutputFlow.flowValues
  apply List.ext_getElem
  · simp only [List.length_ofFn, FiniteNetwork.toInstance_m]
  · intro i first second
    simp only [List.getElem_ofFn]
    rfl

end BuyAtBulkTight.Solver.ExecutableFirstResult

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance firstResultDecEq : DecidableEq V := Classical.decEq _
local instance firstResultDecRel : DecidableRel G.Adj := Classical.decRel _

theorem first_result_eq (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls : ℕ)
    (feasible : ∃ f, (splitNetwork G M x buying rental s t).Feasible f) :
    (runWithState G solver coins hM x hx grid buying rental path calls).1.first =
      ExecutableFirstResult.result (splitNetwork G M x buying rental s t) (2 * M) solver coins feasible := rfl

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.ExecutableFirstResult.output_exact
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.first_result_eq
