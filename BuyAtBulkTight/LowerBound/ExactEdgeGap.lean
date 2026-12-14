import BuyAtBulkTight.LowerBound.LogarithmicEdgeGap
import BuyAtBulkTight.Rounding.RealOptimum

set_option autoImplicit false

/-!
The dyadic gap as a ratio of attained integral and real fractional optima.
In particular, positivity of an exhibited fractional solution is not used
as a substitute for positivity of the optimum.
-/
noncomputable section
namespace BuyAtBulkTight.LowerBound.EdgeGap
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding

theorem chosen_exact_gap (m : ℕ) (hm : 2 ≤ m) :
    ∃ opt lp : ℚ,
      ExactOptima (graphData m (chosenExponent m) (m*m) (by nlinarith)) opt lp ∧
      0 < lp ∧
      0 < realLPValue (graphData m (chosenExponent m) (m*m) (by nlinarith)).toInstance ∧
      ((m : ℝ)/4-1/2) ≤ (opt : ℝ) /
        realLPValue (graphData m (chosenExponent m) (m*m) (by nlinarith)).toInstance := by
  let D := graphData m (chosenExponent m) (m*m) (by nlinarith : 0 < m*m)
  let witness := uniformSolution m (chosenExponent m) (m*m) (by nlinarith : 0 < m*m)
  have hw : D.toInstance.Feasible witness := uniform_feasible _ _ _ _
  have hmpos : 0 < m := by omega
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hmpos
  have hh : 0 < D.requestCount := by
    change 0 < Fintype.card (Request m)
    rw [request_count]
    have hp : 2 ≤ 2^m := by
      calc
        2 = 2^1 := by norm_num
        _ ≤ 2^m := by gcongr; omega
    omega
  have routing_positive : ∀ r : D.toInstance.IntegralRouting,
      0 < integralObjective D.toInstance r := by
    intro r
    have lower := integral_cost_lower m (chosenExponent m) (m*m) (by nlinarith) r
    change _ ≤ integralObjective D.toInstance r at lower
    apply lt_of_lt_of_le _ lower
    positivity
  obtain ⟨opt,lp,hex⟩ := natural_lp_exact_optima D witness hw
  obtain ⟨f,hf,hfval⟩ := hex.1.2.2.1
  have hlp : 0 < lp := by
    by_contra hno
    have hnonpos : lp ≤ 0 := le_of_not_gt hno
    obtain ⟨r,_,hr,_⟩ := natural_lp_rounding_69 D f hf hh
    have hrR : (integralObjective D.toInstance r : ℝ) ≤
        69 * roundingHeight D.requestCount * (lp : ℝ) := by
      rw [← hfval]
      simpa only [integralObjective,lpObjective,Rat.cast_add] using hr
    have hnonposR : (lp : ℝ) ≤ 0 := by exact_mod_cast hnonpos
    have hposR : (0 : ℝ) < integralObjective D.toInstance r := by
      exact_mod_cast routing_positive r
    exact (not_le_of_gt hposR)
      (hrR.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonposR))
  have hrealpos : 0 < realLPValue D.toInstance := by
    rw [hex.2.2]
    exact_mod_cast hlp
  obtain ⟨best,hbest⟩ := hex.1.1
  have hlp_le := hex.1.2.2.2 witness hw
  have hcoef : (0 : ℚ) ≤ (m : ℚ)/4-1/2 := by
    have hm2 : (2 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hgap := chosen_gap_comparison m hm best
  change ((m : ℚ)/4-1/2) * lpObjective D.toInstance witness ≤
    integralObjective D.toInstance best at hgap
  rw [hbest] at hgap
  have hprod : ((m : ℚ)/4-1/2) * lp ≤ opt :=
    (mul_le_mul_of_nonneg_left hlp_le hcoef).trans hgap
  have hratio : ((m : ℚ)/4-1/2) ≤ opt/lp := (le_div_iff₀ hlp).mpr hprod
  refine ⟨opt,lp,hex,hlp,hrealpos,?_⟩
  rw [hex.2.2]
  have hratioR := (Rat.cast_le (K := ℝ)).mpr hratio
  push_cast at hratioR
  exact hratioR

/-- The logarithmic ratio lower bound for actual attained optima of an
edge-only common-sink graph with exactly `2^m-1` requests. -/
theorem edge_exact_gap_exists (m : ℕ) (hm : 2 ≤ m) :
    ∃ D : GraphData,
      D.requestCount = 2^m-1 ∧
      (∀ a, ∃ e, D.location a = Sum.inr e) ∧
      (∃ root, ∀ i, D.target i = root) ∧
    ∃ opt lp : ℚ, ExactOptima D opt lp ∧ 0 < lp ∧
      0 < realLPValue D.toInstance ∧
      ((1/4 : ℝ) * Real.logb 2 (D.requestCount+1) - 1/2) ≤
        (opt : ℝ) / realLPValue D.toInstance := by
  let D := graphData m (chosenExponent m) (m*m) (by nlinarith : 0 < m*m)
  obtain ⟨count,edges,sink⟩ := graph_scope m (chosenExponent m) (m*m) (by nlinarith)
  obtain ⟨opt,lp,hex,hlp,hreal,hgap⟩ := chosen_exact_gap m hm
  refine ⟨D,count,edges,sink,opt,lp,hex,hlp,hreal,?_⟩
  have hlog : Real.logb 2 (D.requestCount+1) = m := by
    simpa only [Nat.cast_add,Nat.cast_one] using log_request_count m
  rw [hlog]
  linarith

#print axioms chosen_exact_gap
#print axioms edge_exact_gap_exists

end BuyAtBulkTight.LowerBound.EdgeGap
