import BuyAtBulkTight.Solver.ExecutableSequentialSolveBounds
import BuyAtBulkTight.Solver.BoundedParameters

set_option autoImplicit false

/-! Named paper-parameter contracts for the actual sweep-and-selection
program. The horizon and grid-error premises are derived here from the
paper formulas and a proved cost-support bound. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialSelection

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential

local instance namedSolveDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance namedSolveDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (solver : ExecutableMinCostFlow.Solver)
  (coins : ℕ → Bool) (darts rentals : Fin h → ℕ)
local instance namedSolvePaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def accuracyContract (c : Parameters) (B K w guard limit flowTable T : ℕ)
    (requests : 0 < h) (row : Fin n → ℤ) (reference : family.system.FractionalRouting) : Contract where
  pre := (contract family c solver coins darts rentals B K w guard limit flowTable T row).pre
  post args before index after :=
    (contract family c solver coins darts rentals B K w guard limit flowTable T row).post args before index after ∧
    (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests index).cost ≤
      (1 + 6 * c.eta) * reference.cost
  cost := (contract family c solver coins darts rentals B K w guard limit flowTable T row).cost

/-- Literal `M = r*h^2*K^2` and the binary-logarithmic sweep count.
The comparator and support appear only in the correctness proof. -/
theorem paper_program_accuracy (r K B w guard limit flowTable : ℕ)
    (support : family.system.CostSupport r) (resources : 0 < r) (requests : 0 < h) (precision : 4 ≤ K)
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (row : Fin n → ℤ) (rowBound : ∀ v, (row v).natAbs ≤ B)
    (Q : ℝ) (nonnegative : 0 ≤ Q) (coefficientBound : ∀ v, family.system.buying v ≤ (h : ℝ) * Q)
    (reference : family.system.FractionalRouting) (lower : Q ≤ reference.cost) :
    let c := parameters r h K resources requests precision
    MeetsContract w (program solver) 0
      (accuracyContract family solver coins darts rentals c B K w guard limit flowTable
        (paperSweepCount (denominator r h K) K) requests row reference) := by
  let c := parameters r h K resources requests precision
  have grid : family.system.gridError c ≤ 2 * c.eta ^ 2 * reference.cost := by
    apply (support.grid_error K resources requests precision Q nonnegative coefficientBound).trans
    exact mul_le_mul_of_nonneg_left lower (by positivity)
  exact program_approximation_meetsContract family c solver coins darts rentals
    B K w guard limit flowTable (paperSweepCount (denominator r h K) K)
    requests (paperSweepCount_pos c.positive (by omega)) (by omega) rfl buying rental row rowBound
    (paperSweepCount_horizon c.positive (by omega)) reference grid

/-- Section 13's independent aspect cap `A*Q` uses the actual bounded
denominator `M = r*h*A*K^2`, with the same fixed program and stored result. -/
theorem bounded_program_accuracy (r A K B w guard limit flowTable : ℕ)
    (support : family.system.CostSupport r) (resources : 0 < r) (requests : 0 < h)
    (aspect : 0 < A) (precision : 4 ≤ K)
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (row : Fin n → ℤ) (rowBound : ∀ v, (row v).natAbs ≤ B)
    (Q : ℝ) (nonnegative : 0 ≤ Q) (coefficientBound : ∀ v, family.system.buying v ≤ (A : ℝ) * Q)
    (reference : family.system.FractionalRouting) (lower : Q ≤ reference.cost) :
    let c := boundedParameters r h A K resources requests aspect precision
    MeetsContract w (program solver) 0
      (accuracyContract family solver coins darts rentals c B K w guard limit flowTable
        (paperSweepCount (boundedDenominator r h A K) K) requests row reference) := by
  let c := boundedParameters r h A K resources requests aspect precision
  have grid : family.system.gridError c ≤ 2 * c.eta ^ 2 * reference.cost := by
    apply (support.bounded_grid_error A K resources requests aspect precision Q nonnegative coefficientBound).trans
    exact mul_le_mul_of_nonneg_left lower (by positivity)
  exact program_approximation_meetsContract family c solver coins darts rentals
    B K w guard limit flowTable (paperSweepCount (boundedDenominator r h A K) K)
    requests (paperSweepCount_pos c.positive (by omega)) (by omega) rfl buying rental row rowBound
    (paperSweepCount_horizon c.positive (by omega)) reference grid

end BuyAtBulkTight.Solver.ExecutableSequentialSelection

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.paper_program_accuracy
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.bounded_program_accuracy
