import BuyAtBulkTight.Solver.GraphSolver

set_option autoImplicit false

/-! Composing the actual approximate LP run with the strong 68.4H rounder. -/
noncomputable section
namespace BuyAtBulkTight.Solver.GraphSolver
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge

variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)

def optimizedFlow : D.toInstance.FractionalSolution :=
  run D seed hseed hh (1/250) (by norm_num)

theorem optimizedFlow_feasible : D.toInstance.Feasible (optimizedFlow D seed hseed hh) :=
  run_feasible D seed hseed hh (1/250) (by norm_num)

theorem optimizedFlow_cost :
    (lpObjective D.toInstance (optimizedFlow D seed hseed hh) : ℝ) ≤
      (251/250:ℝ)*realLPValue D.toInstance := by
  have hc := (run_accuracy D seed hseed hh (1/250) (by norm_num) (by norm_num)).2
  norm_num at hc
  exact hc

include seed hseed hh in
theorem real_value_nonneg : 0 ≤ realLPValue D.toInstance := by
  classical
  have hc := optimizedFlow_cost D seed hseed hh
  have hn := Deletion.objective_nonneg (nodeInput D (optimizedFlow D seed hseed hh)
    (optimizedFlow_feasible D seed hseed hh)) (GraphInitial.demand D) (GraphInitial.demand_nonneg D)
  rw [GraphInitial.node_objective] at hn
  nlinarith

/-- The 69H approximation after the specified epsilon=1/250 price-update run.
This theorem contains no fractional optimization or rounding oracle premise. -/
theorem combinatorial_69_rounding :
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D (optimizedFlow D seed hseed hh) routing ∧
      (integralObjective D.toInstance routing : ℝ) ≤
        69*roundingHeight D.requestCount*realLPValue D.toInstance ∧
      (∀ g : RealFractionalSolution D.toInstance, RealFeasible D.toInstance g →
        (integralObjective D.toInstance routing : ℝ) ≤
          69*roundingHeight D.requestCount*realLPObjective D.toInstance g) ∧
      ∀ i, D.toInstance.fractionalLength (optimizedFlow D seed hseed hh) i = 0 →
        D.toInstance.pathLength (routing.path i) = 0 := by
  obtain ⟨routing,hs,hcost,hzero⟩ := natural_lp_objective_strong D
    (optimizedFlow D seed hseed hh) (optimizedFlow_feasible D seed hseed hh) hh
  have hstrong : (integralObjective D.toInstance routing : ℝ) ≤
      (342/5:ℝ)*roundingHeight D.requestCount*
        (lpObjective D.toInstance (optimizedFlow D seed hseed hh) : ℝ) := by
    simpa only [integralObjective,lpObjective,Rat.cast_add] using hcost
  have hF := real_value_nonneg D seed hseed hh
  have hbound : (integralObjective D.toInstance routing : ℝ) ≤
      69*roundingHeight D.requestCount*realLPValue D.toInstance := by
    calc
      _ ≤ (342/5:ℝ)*roundingHeight D.requestCount*
          (lpObjective D.toInstance (optimizedFlow D seed hseed hh) : ℝ) := hstrong
      _ ≤ (342/5:ℝ)*roundingHeight D.requestCount*((251/250:ℝ)*realLPValue D.toInstance) :=
        mul_le_mul_of_nonneg_left (optimizedFlow_cost D seed hseed hh) (by positivity)
      _ = ((342/5:ℝ)*(1+1/250))*(roundingHeight D.requestCount*realLPValue D.toInstance) := by ring
      _ ≤ 69*(roundingHeight D.requestCount*realLPValue D.toInstance) :=
        mul_le_mul_of_nonneg_right Numerics.rounding_slack.le (mul_nonneg (Nat.cast_nonneg _) hF)
      _ = _ := by ring
  refine ⟨routing,hs,hbound,?_,hzero⟩
  intro g hg
  obtain ⟨best,hbest,hmin⟩ := NodeReduction.exists_optimal_canonical D seed hseed
  have scalar := naturalLPScalarOptimum D.toInstance best hbest (fun f hf => hmin f hf)
  have hcmp : realLPValue D.toInstance ≤ realLPObjective D.toInstance g := by
    rw [scalar.2.2.2.2]
    exact scalar.2.2.1 g hg
  exact hbound.trans (mul_le_mul_of_nonneg_left hcmp (by positivity))

#print axioms combinatorial_69_rounding

end BuyAtBulkTight.Solver.GraphSolver
