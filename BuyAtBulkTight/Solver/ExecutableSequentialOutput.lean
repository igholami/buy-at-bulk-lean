import BuyAtBulkTight.Solver.ExecutableSequentialNamed

set_option autoImplicit false

/-! Common denominator, support, and exact resource-array interpretation
for the candidate returned by the physical sequential program. Path
decompositions remain proof-side descriptions of the retained raw flow. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialSelection

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential
open ExecutableSequentialLoop ExecutableSequentialSweeps ExecutableCandidateCost

local instance solveOutputDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance solveOutputDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h)
local instance solveOutputPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

theorem oracle_grid (M : ℕ) (positive : 0 < M) (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool) :
    (family.oracle M positive solver coins).GridValued family.system M := by
  intro i x grid bounds p
  exact (ExecutableOrderedResponse.pathFlow_spec (family.dartOrder i)
    (family.request M positive x grid bounds i) solver coins).1 p

theorem oracle_support (M : ℕ) (positive : 0 < M) (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (i : Fin h) (x : Fin n → ℝ) (grid : ∀ v, OnGrid M (x v))
    (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) :
    ((family.oracle M positive solver coins).solve i x grid bounds).flow.positiveSupport.card ≤
      family.dartCount i + 1 := by
  have count : Fintype.card (family.graphs i).Dart = family.dartCount i := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (family.dartOrder i)
  rw [← count]
  exact (ExecutableOrderedResponse.pathFlow_spec (family.dartOrder i)
    (family.request M positive x grid bounds i) solver coins).2.1

variable (c : Parameters) (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

theorem candidate_onGrid (requests : 0 < h) (index : ℕ) :
    ResourceSystem.FractionalRouting.OnGrid family.system c.denominator
      (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests index) := by
  apply family.system.candidate_onGrid c.denominator requests
  intro i p
  exact oracle_grid family c.denominator c.positive solver coins i _ _ _ p

theorem candidate_sparse (requests : 0 < h) (index : ℕ) (i : Fin h) :
    ((family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests index).flow i).positiveSupport.card ≤
      family.dartCount i + 1 :=
  oracle_support family c.denominator c.positive solver coins i _ _ _

variable (darts rentals : Fin h → ℕ)

/-- The two retained resource segments give exactly the load of the
returned feasible routing, with the common denominator `M`. -/
theorem returned_load (requests : 0 < h)
    {B K w guard limit flowTable T : ℕ} {row : Fin n → ℤ}
    {args : List ℕ} {before after : ℕ → ℕ} {index : ℕ}
    (post : (contract family c solver coins darts rentals B K w guard limit flowTable T row).post
      args before index after) (i : Fin h) (v : Fin n) :
    (units (after (args.getD 7 0 + index)) after i v : ℝ) = (c.denominator : ℝ) *
      family.system.load i
        ((family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests index).flow i) v := by
  obtain ⟨heapEnd, saved⟩ := returned_snapshot family c solver coins darts rentals post
  have identity := units_cast family c solver coins saved.2.2 (initialFlows family) i v
  have same := family.system.recordedCandidate_eq c
    (family.oracle c.denominator c.positive solver coins) requests index (initialFlows family)
  change (units (after (args.getD 7 0 + index)) after i v : ℝ) = (c.denominator : ℝ) *
    family.system.load i ((family.system.recordedCandidate c
      (family.oracle c.denominator c.positive solver coins) requests
      (family.system.start c (family.oracle c.denominator c.positive solver coins) index)
      (initialFlows family)).flow i) v at identity
  rw [same] at identity
  exact identity

/-- The maximum across the selected table's request entries is exactly
the common-denominator opening of the returned candidate. -/
theorem returned_opening (requests : 0 < h)
    {B K w guard limit flowTable T : ℕ} {row : Fin n → ℤ}
    {args : List ℕ} {before after : ℕ → ℕ} {index : ℕ}
    (post : (contract family c solver coins darts rentals B K w guard limit flowTable T row).post
      args before index after) (v : Fin n) :
    (maximumUnits (h := h) (after (args.getD 7 0 + index)) after v : ℝ) = (c.denominator : ℝ) *
      (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests index).opening v := by
  obtain ⟨heapEnd, saved⟩ := returned_snapshot family c solver coins darts rentals post
  have identity := maximum_cast family c solver coins requests saved.2.2 (initialFlows family) v
  rw [ResourceSystem.recordedCandidate_eq] at identity
  exact identity

end BuyAtBulkTight.Solver.ExecutableSequentialSelection

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.oracle_grid
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.candidate_sparse
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.returned_load
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.returned_opening
