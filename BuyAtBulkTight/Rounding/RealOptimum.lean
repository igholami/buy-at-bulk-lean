import BuyAtBulkTight.Rounding.LPOptimum
import BuyAtBulk.EdgeOnlyGap.Items.NaturalLPScalarOptimum
import BuyAtBulk.EdgeOnlyGap.Items.ExactOptimaScalarBridge
import BuyAtBulk.EdgeOnlyGap.Items.IntegralAttainment

set_option autoImplicit false

/-!
Exact attainment over all real feasible flows, and the tight upper bound
against that real optimum. This reuses the proved rational/real finite-LP
correspondence, not an assumption that an exhibited feasible cost is optimal.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open GraphBridge

theorem feasible_has_integral_routing (D : GraphData)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :
    Nonempty D.toInstance.IntegralRouting := by
  classical
  have allowed : ∀ i, ∃ p, D.toInstance.allowed i p = true := by
    intro i
    by_contra hno
    push_neg at hno
    have hzero : ∑ p, f.flow i p = 0 :=
      Finset.sum_eq_zero fun p _ => hf.2.2.1 i p (by simpa using hno p)
    have hone := hf.2.2.2.1 i
    rw [hzero] at hone
    exact zero_ne_one hone
  exact ⟨⟨fun i => (allowed i).choose, fun i => (allowed i).choose_spec⟩⟩

/-- Both attained optima, including the minimum over every real feasible
path-flow assignment in the complete natural LP. -/
theorem natural_lp_exact_optima (D : GraphData)
    (seed : D.toInstance.FractionalSolution) (hseed : D.toInstance.Feasible seed) :
    ∃ opt lp : ℚ, ExactOptima D opt lp := by
  obtain ⟨f,hf,hmin⟩ := NodeReduction.exists_optimal_canonical D seed hseed
  obtain ⟨route⟩ := feasible_has_integral_routing D f hf
  obtain ⟨best,hbest⟩ := integralAttainment D route
  refine ⟨integralObjective D.toInstance best,lpObjective D.toInstance f,?_⟩
  rw [← exactOptimaScalarBridge]
  exact ⟨⟨best,rfl⟩,hbest,⟨f,hf,rfl⟩,fun g hg => hmin g hg⟩

/-- The 69H guarantee against the actual real LP infimum, with an attained
real minimizer and a comparison against every real feasible solution. -/
theorem natural_lp_real_optimum_rounding (D : GraphData)
    (seed : D.toInstance.FractionalSolution) (hseed : D.toInstance.Feasible seed)
    (hh : 0 < D.requestCount) :
    ∃ f : D.toInstance.FractionalSolution, D.toInstance.Feasible f ∧
      RealLPMinimum D.toInstance (lpObjective D.toInstance f : ℝ) ∧
      realLPValue D.toInstance = (lpObjective D.toInstance f : ℝ) ∧
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D f routing ∧
      (integralObjective D.toInstance routing : ℝ) ≤
        69 * roundingHeight D.requestCount * realLPValue D.toInstance ∧
      (∀ g : RealFractionalSolution D.toInstance, RealFeasible D.toInstance g →
        (integralObjective D.toInstance routing : ℝ) ≤
          69 * roundingHeight D.requestCount * realLPObjective D.toInstance g) ∧
      ∀ i, D.toInstance.fractionalLength f i = 0 →
        D.toInstance.pathLength (routing.path i) = 0 := by
  obtain ⟨f,hf,hmin,routing,hs,hcost,hzero⟩ :=
    natural_lp_optimum_rounding D seed hseed hh
  have scalar := naturalLPScalarOptimum D.toInstance f hf (fun g hg => hmin g hg)
  have hr : (integralObjective D.toInstance routing : ℝ) ≤
      69 * roundingHeight D.requestCount * (lpObjective D.toInstance f : ℝ) := by
    simpa only [integralObjective,lpObjective,Rat.cast_add] using hcost f hf
  refine ⟨f,hf,scalar.2.2.2.1,scalar.2.2.2.2,routing,hs,?_,?_,hzero⟩
  · simpa only [scalar.2.2.2.2] using hr
  · intro g hg
    exact hr.trans (mul_le_mul_of_nonneg_left (scalar.2.2.1 g hg) (by positivity))

#print axioms natural_lp_exact_optima
#print axioms natural_lp_real_optimum_rounding

end BuyAtBulkTight.Rounding
