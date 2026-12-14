import BuyAtBulkTight.Solver.BoundedRawRational

/-!
# Original-graph routing bound after the bounded raw-input solver

This mathematical composition uses the already proved support-preserving
rounder. The specialised periodic-grid machine and its total running time
are separate execution refinements.
-/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.WordRam BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _

variable (D : GraphData) (data : RawGraphInput D)
  (seed : D.toInstance.FractionalSolution) (hseed : D.toInstance.Feasible seed)
  (hh : 0 < D.requestCount)

def optimizedFlow : D.toInstance.FractionalSolution :=
  run D data seed hseed hh reciprocalStep (by decide)

theorem optimizedFlow_feasible : D.toInstance.Feasible (optimizedFlow D data seed hseed hh) :=
  run_feasible D data seed hseed hh reciprocalStep (by decide)

include seed hseed hh in
theorem real_value_nonnegative : 0 ≤ realLPValue D.toInstance := by
  letI : ∀ i, Nonempty (Sequential.GraphBridge.NodePath D i) :=
    Sequential.GraphBridge.nodePath_nonempty D (castFractional D.toInstance seed)
      ((realLPCast D.toInstance seed).1.mpr hseed)
  obtain ⟨f, _, value, _, _⟩ := Sequential.GraphBridge.exists_minimum_with_scale D seed hseed hh
  rw [← value]
  exact add_nonneg f.buying_nonneg f.rental_nonneg

theorem optimizedFlow_cost :
    (lpObjective D.toInstance (optimizedFlow D data seed hseed hh) : ℝ) ≤
      (251 / 250 : ℝ) * realLPValue D.toInstance := by
  have result := (run_accuracy D data seed hseed hh reciprocalStep (by decide)).2
  have slack : ((1 + 6 * ((1 : ℝ) / reciprocalStep)) * (1 + (1 : ℝ) / reciprocalStep) *
      (inputFactor : ℝ) ^ 2) ≤ 251 / 250 := by norm_num [inputFactor, reciprocalStep]
  exact result.trans (mul_le_mul_of_nonneg_right slack
    (real_value_nonnegative D seed hseed hh))

/-- The original natural-LP guarantee depends on the actual raw-input
rounding and bounded sequential run, with original support and zero budgets. -/
theorem bounded_raw_69_rounding :
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D (optimizedFlow D data seed hseed hh) routing ∧
      (integralObjective D.toInstance routing : ℝ) ≤
        69 * roundingHeight D.requestCount * realLPValue D.toInstance ∧
      (∀ g : RealFractionalSolution D.toInstance, RealFeasible D.toInstance g →
        (integralObjective D.toInstance routing : ℝ) ≤
          69 * roundingHeight D.requestCount * realLPObjective D.toInstance g) ∧
      ∀ i, D.toInstance.fractionalLength (optimizedFlow D data seed hseed hh) i = 0 →
        D.toInstance.pathLength (routing.path i) = 0 := by
  obtain ⟨routing, support, cost, zero⟩ := natural_lp_objective_strong D
    (optimizedFlow D data seed hseed hh) (optimizedFlow_feasible D data seed hseed hh) hh
  have strong : (integralObjective D.toInstance routing : ℝ) ≤
      (342 / 5 : ℝ) * roundingHeight D.requestCount *
        (lpObjective D.toInstance (optimizedFlow D data seed hseed hh) : ℝ) := by
    simpa only [integralObjective, lpObjective, Rat.cast_add] using cost
  have nonnegative := real_value_nonnegative D seed hseed hh
  have bound : (integralObjective D.toInstance routing : ℝ) ≤
      69 * roundingHeight D.requestCount * realLPValue D.toInstance := by
    calc
      _ ≤ (342 / 5 : ℝ) * roundingHeight D.requestCount *
          ((251 / 250 : ℝ) * realLPValue D.toInstance) :=
        strong.trans (mul_le_mul_of_nonneg_left
          (optimizedFlow_cost D data seed hseed hh) (by positivity))
      _ = ((342 / 5 : ℝ) * (1 + 1 / 250)) *
          (roundingHeight D.requestCount * realLPValue D.toInstance) := by ring
      _ ≤ 69 * (roundingHeight D.requestCount * realLPValue D.toInstance) :=
        mul_le_mul_of_nonneg_right Numerics.rounding_slack.le
          (mul_nonneg (Nat.cast_nonneg _) nonnegative)
      _ = _ := by ring
  refine ⟨routing, support, bound, ?_, zero⟩
  intro g feasible
  obtain ⟨best, bestFeasible, minimum⟩ := NodeReduction.exists_optimal_canonical D seed hseed
  have scalar := naturalLPScalarOptimum D.toInstance best bestFeasible
    (fun f hf => minimum f hf)
  have comparator : realLPValue D.toInstance ≤ realLPObjective D.toInstance g := by
    rw [scalar.2.2.2.2]
    exact scalar.2.2.1 g feasible
  exact bound.trans (mul_le_mul_of_nonneg_left comparator (by positivity))

end BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal

#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal.bounded_raw_69_rounding
