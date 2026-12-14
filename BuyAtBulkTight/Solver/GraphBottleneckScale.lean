import BuyAtBulkTight.Solver.RationalBottleneck
import BuyAtBulkTight.Solver.GraphCostSupport
import BuyAtBulkTight.Solver.SequentialGraphBounds

/-! The Section 13 rational scale and its exact original-LP comparison.
Rational coefficients and the `n+m` support are derived from the graph.
The supplied feasible seed establishes path nonemptiness only; the selected
scale depends on the input coefficients and allowed paths, not on its cost. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulk.EdgeOnlyGap OriginalParameterBounds
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable

def rationalCosts (D : GraphData) : (system D).RationalCosts where
  buying v := ⟨nodeCost D D.buying v, nodeCost_nonneg D D.buying D.buying_nonneg v⟩
  rental i v := ⟨D.demand i * nodeCost D D.length v,
    mul_nonneg (D.demand_pos i).le (nodeCost_nonneg D D.length D.length_nonneg v)⟩
  buying_eq v := by rfl
  rental_eq i v := by
    change ((D.demand i * nodeCost D D.length v : ℚ) : ℝ) = _
    rw [Rat.cast_mul]
    rfl

variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)

include seed hseed in
private theorem seedPathNonempty : ∀ i, Nonempty (NodePath D i) :=
  nodePath_nonempty D (castFractional D.toInstance seed)
    ((realLPCast D.toInstance seed).1.mpr hseed)

def boundedAspect : ℕ := 4 * graphSize D * D.requestCount

def bottleneckScale : ℚ := by
  letI := seedPathNonempty D seed hseed
  exact (rationalCosts D).scale hh

def bottleneckInitial : RealFractionalSolution D.toInstance := by
  letI := seedPathNonempty D seed hseed
  exact toReal D ((system D).bottleneckRouting hh)

theorem bottleneckInitial_feasible :
    RealFeasible D.toInstance (bottleneckInitial D seed hseed hh) := toReal_feasible D _

theorem bottleneckScale_nonneg : 0 ≤ bottleneckScale D seed hseed hh := by
  letI := seedPathNonempty D seed hseed
  exact (rationalCosts D).scale_nonneg hh

theorem bottleneckScale_le_cost (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) :
    (bottleneckScale D seed hseed hh : ℝ) ≤ realLPObjective D.toInstance f := by
  letI := seedPathNonempty D seed hseed
  by_cases zero : (rationalCosts D).bottleneck hh = 0
  · have hz := (rationalCosts D).scale_zero_iff hh
    have zeroScale : bottleneckScale D seed hseed hh = 0 := hz.mpr zero
    rw [zeroScale, Rat.cast_zero, ← ofReal_cost D f hf]
    exact add_nonneg (ofReal D f hf).buying_nonneg (ofReal D f hf).rental_nonneg
  · simpa only [ofReal_cost, bottleneckScale] using
      ((rationalCosts D).scale_comparison (costSupport D) hh zero).1 (ofReal D f hf)

theorem bottleneckInitial_bound :
    realLPObjective D.toInstance (bottleneckInitial D seed hseed hh) ≤
      (boundedAspect D : ℝ) * (bottleneckScale D seed hseed hh : ℝ) := by
  letI := seedPathNonempty D seed hseed
  rw [bottleneckInitial, toReal_cost]
  by_cases zero : (rationalCosts D).bottleneck hh = 0
  · have zeroScale : (rationalCosts D).scale hh = 0 :=
      ((rationalCosts D).scale_zero_iff hh).mpr zero
    rw [(rationalCosts D).zero_scale_optimal (costSupport D) hh zeroScale]
    change 0 ≤ (boundedAspect D : ℝ) * ((rationalCosts D).scale hh : ℝ)
    rw [zeroScale, Rat.cast_zero, mul_zero]
  · convert ((rationalCosts D).scale_comparison (costSupport D) hh zero).2 using 1
    simp only [boundedAspect, bottleneckScale, Nat.cast_mul, Nat.cast_ofNat]

/-- The attained original real LP value has exactly the scale bracket used by
the bounded-word implementation. The zero branch is included. -/
theorem bottleneckScale_realLP :
    (bottleneckScale D seed hseed hh : ℝ) ≤ realLPValue D.toInstance ∧
      realLPValue D.toInstance ≤
        (boundedAspect D : ℝ) * (bottleneckScale D seed hseed hh : ℝ) := by
  letI := seedPathNonempty D seed hseed
  obtain ⟨f, hf, minimum⟩ := NodeReduction.exists_optimal_canonical D seed hseed
  have lower := bottleneckScale_le_cost D seed hseed hh
    (castFractional D.toInstance f) ((realLPCast D.toInstance f).1.mpr hf)
  rw [(realLPCast D.toInstance f).2] at lower
  have value := lifted_minimum_value D f hf (fun g hg => minimum g hg)
  rw [ofRational_cost] at value
  refine ⟨by simpa only [value] using lower, ?_⟩
  have min := rational_minimum D f hf (fun g hg => minimum g hg)
    ((system D).bottleneckRouting hh)
  rw [ofRational_cost, value] at min
  apply min.trans
  simpa only [bottleneckInitial, toReal_cost] using bottleneckInitial_bound D seed hseed hh

theorem bottleneckScale_zero_iff_realLP_zero :
    bottleneckScale D seed hseed hh = 0 ↔ realLPValue D.toInstance = 0 := by
  have bounds := bottleneckScale_realLP D seed hseed hh
  have nonnegative : (0 : ℝ) ≤ (bottleneckScale D seed hseed hh : ℝ) := by
    exact_mod_cast bottleneckScale_nonneg D seed hseed hh
  constructor
  · intro zero
    rw [zero, Rat.cast_zero, mul_zero] at bounds
    exact le_antisymm bounds.2 bounds.1
  · intro zero
    rw [zero] at bounds
    exact_mod_cast le_antisymm bounds.1 nonnegative

include hh in
theorem boundedAspect_positive : 0 < boundedAspect D := by
  exact Nat.mul_pos (Nat.mul_pos (by decide) (graphSize_positive D hh)) hh

end BuyAtBulkTight.Solver.Sequential.GraphBridge

#print axioms BuyAtBulkTight.Solver.Sequential.GraphBridge.bottleneckScale_realLP
#print axioms BuyAtBulkTight.Solver.Sequential.GraphBridge.bottleneckScale_zero_iff_realLP_zero
