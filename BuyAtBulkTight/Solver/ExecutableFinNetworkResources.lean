import BuyAtBulkTight.Solver.ExecutableFinMinCostFlow
import BuyAtBulkTight.Solver.ExecutableNetworkResources

set_option autoImplicit false

/-!
# Resource bounds for the native-index MCF execution

This separate wrapper keeps the execution adapter independent of the sparse
graph oracle that will call it. All bounds use the explicitly ordered input
and the same recorded machine execution whose words define the result.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableFinMinCostFlow

open WordRAM MinCostFlow ExecutableMinCostFlow ExecutableFinNetworkEncoding
open ExecutableNetworkBounds

variable {n m : ℕ} (N : FiniteNetwork (Fin n) (Fin m))

theorem input_bounds (capacity cost demand : ℕ)
    (inputs : Sequential.SparseRestricted.NetworkInputBounds N capacity cost demand) :
    EncodingBounds (toInstance N) n m capacity cost demand := by
  apply encodingBounds_of_data _ (valid N) _ _ _ _ _ le_rfl (toInstance_m N).le
  constructor
  · intro edge member
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
    have bounds := inputs.1 e
    refine ⟨?_, bounds.2.2.1, bounds.2.2.2⟩
    change (N.lower e).natAbs ≤ capacity
    rw [bounds.1, Int.natAbs_zero]
    exact Nat.zero_le _
  · intro z member
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
    exact inputs.2 v

theorem resource_bounds (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (capacity cost demand : ℕ)
    (inputs : Sequential.SparseRestricted.NetworkInputBounds N capacity cost demand) :
    ((answer solver N coins).cost : ℝ) ≤
      timeEnvelope solver.timeConstant solver.exponent (toInstance N).m n m capacity cost demand ∧
    wordSize solver.wordConstant (toInstance N).encode ≤
      wordBound solver.wordConstant n m capacity cost demand := by
  have bounds := input_bounds N capacity cost demand inputs
  exact ⟨(answer solver N coins).time_bound.trans
    (timeBound_le (toInstance N) solver.timeConstant solver.exponent n m capacity cost demand bounds),
    bounds.word_size solver.wordConstant⟩

end BuyAtBulkTight.Solver.ExecutableFinMinCostFlow

#print axioms BuyAtBulkTight.Solver.ExecutableFinMinCostFlow.resource_bounds
