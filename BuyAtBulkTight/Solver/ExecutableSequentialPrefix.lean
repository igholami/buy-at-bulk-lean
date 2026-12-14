import BuyAtBulkTight.Solver.ExecutableSequentialRefinement

set_option autoImplicit false

/-!
# The actual stored update refines the recorded sequential prefix

This is the per-step induction interface for the outer request loop. It
uses the ordered machine-derived oracle at every prefix and retains that
same execution's semantic path witness in the recorded flow field. The
statement concerns a concrete checked step and does not charge or claim a
separate unimplemented loop driver.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequential

open Sequential ExecutableOrderedResponse

local instance prefixDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance prefixDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

local instance prefixPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

/-- The actual array update gives the next recorded opening for the same
oracle used throughout the prefix recursion. -/
theorem stored_prefix_step {B K w heap returned : ℕ} {before after : ℕ → ℕ}
    (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (start : GridOpening (Fin n) c)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)))
    (k : ℕ) (within : k < h) :
    let previous := family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) start initial k
    ExecutableOrderedStep.Output (family.dartOrder ⟨k, within⟩)
      (family.gridRequest c ⟨k, within⟩ previous.opening) solver coins B K w heap returned before after →
    ∀ v, (after (returned - 3 * n + 3 * v.val) : ℝ) / c.denominator =
      (family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins)
        start initial (k + 1)).opening.value v := by
  dsimp only
  intro post v
  let previous := family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) start initial k
  have next := stored_nextOpening family c solver coins positive eta ⟨k, within⟩ previous.opening post v
  rw [ResourceSystem.recordedPrefix, dif_pos within]
  change (after (returned - 3 * n + 3 * v.val) : ℝ) / c.denominator =
    (family.system.advance c ⟨k, within⟩ previous.opening
      (family.system.openingResponse c (family.oracle c.denominator c.positive solver coins)
        ⟨k, within⟩ previous.opening)).value v
  rw [ResourceSystem.advance_response]
  exact next

/-- The recorded flow is the semantic decoding of the same actual first
machine output, rather than the output of another oracle selection. -/
theorem prefix_step_flow (start : GridOpening (Fin n) c)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)))
    (k : ℕ) (within : k < h) :
    let previous := family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) start initial k
    (family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins)
      start initial (k + 1)).flows ⟨k, within⟩ =
      pathFlow (family.dartOrder ⟨k, within⟩) (family.gridRequest c ⟨k, within⟩ previous.opening) solver coins := by
  dsimp only
  rw [ResourceSystem.recordedPrefix, dif_pos within]
  simp only [Function.update_self]
  rfl

end BuyAtBulkTight.Solver.ExecutableSequential

#print axioms BuyAtBulkTight.Solver.ExecutableSequential.stored_prefix_step
#print axioms BuyAtBulkTight.Solver.ExecutableSequential.prefix_step_flow
