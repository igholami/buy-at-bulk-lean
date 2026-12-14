import BuyAtBulkTight.WordRam.InputEncoding
import BuyAtBulk.EdgeOnlyGap.Items.RealFeasible
import BuyAtBulk.EdgeOnlyGap.Items.RealLPObjective
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The actual initial rounding of the original instance

All three input coefficient arrays are rounded by the computable eighteen-bit
procedure.  The incidence data and feasible set are unchanged.  The objective
comparison holds for every feasible real path flow, including irrational flows.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

/-- The original finite incidence data with the decoded rounded coefficients. -/
def roundInstance (I : Instance) : Instance where
  resourceCount := I.resourceCount
  requestCount := I.requestCount
  pathCount := I.pathCount
  allowed := I.allowed
  uses := I.uses
  buying := fun a => (roundNonnegativeRat (I.buying a)).value
  length := fun a => (roundNonnegativeRat (I.length a)).value
  demand := fun i => (roundNonnegativeRat (I.demand i)).value
  buying_nonneg := fun a => (I.buying_nonneg a).trans
    (roundNonnegativeRat_bounds _ (I.buying_nonneg a)).1
  length_nonneg := fun a => (I.length_nonneg a).trans
    (roundNonnegativeRat_bounds _ (I.length_nonneg a)).1
  demand_pos := fun i => (I.demand_pos i).trans_le
    (roundNonnegativeRat_bounds _ (I.demand_pos i).le).1

/-- This transport copies the actual opening and path-flow coordinates. -/
def roundSolution (I : Instance) (f : I.FractionalSolution) :
    (roundInstance I).FractionalSolution := ⟨f.opening, f.flow⟩

@[simp] theorem roundInstance_feasible (I : Instance) (f : I.FractionalSolution) :
    (roundInstance I).Feasible (roundSolution I f) ↔ I.Feasible f := Iff.rfl

@[simp] theorem roundInstance_realFeasible (I : Instance) (f : RealFractionalSolution I) :
    RealFeasible (roundInstance I) f ↔ RealFeasible I f := Iff.rfl

theorem inputFactor_ge_one : (1 : ℚ) ≤ inputFactor := by
  norm_num [inputFactor, reciprocalStep]

theorem inputFactor_pos : (0 : ℚ) < inputFactor := lt_of_lt_of_le zero_lt_one inputFactor_ge_one

theorem roundInstance_buying_bounds (I : Instance) (a : Fin I.resourceCount) :
    I.buying a ≤ (roundInstance I).buying a ∧
      (roundInstance I).buying a ≤ inputFactor * I.buying a :=
  roundNonnegativeRat_bounds _ (I.buying_nonneg a)

theorem roundInstance_length_bounds (I : Instance) (a : Fin I.resourceCount) :
    I.length a ≤ (roundInstance I).length a ∧
      (roundInstance I).length a ≤ inputFactor * I.length a :=
  roundNonnegativeRat_bounds _ (I.length_nonneg a)

theorem roundInstance_demand_bounds (I : Instance) (i : Fin I.requestCount) :
    I.demand i ≤ (roundInstance I).demand i ∧
      (roundInstance I).demand i ≤ inputFactor * I.demand i :=
  roundNonnegativeRat_bounds _ (I.demand_pos i).le

@[simp] theorem roundInstance_buying_zero (I : Instance) (a : Fin I.resourceCount) :
    (roundInstance I).buying a = 0 ↔ I.buying a = 0 :=
  roundNonnegativeRat_zero_iff _ (I.buying_nonneg a)

@[simp] theorem roundInstance_length_zero (I : Instance) (a : Fin I.resourceCount) :
    (roundInstance I).length a = 0 ↔ I.length a = 0 :=
  roundNonnegativeRat_zero_iff _ (I.length_nonneg a)

theorem roundInstance_pathLength_bounds (I : Instance) (p : Fin I.pathCount) :
    I.pathLength p ≤ (roundInstance I).pathLength p ∧
      (roundInstance I).pathLength p ≤ inputFactor * I.pathLength p := by
  constructor
  · exact Finset.sum_le_sum fun a _ => (roundInstance_length_bounds I a).1
  · change (∑ a ∈ I.uses p, _) ≤ inputFactor * ∑ a ∈ I.uses p, _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (roundInstance_length_bounds I a).2

theorem roundInstance_rentalCoefficient_bounds (I : Instance) (i : Fin I.requestCount)
    (a : Fin I.resourceCount) :
    I.demand i * I.length a ≤ (roundInstance I).demand i * (roundInstance I).length a ∧
      (roundInstance I).demand i * (roundInstance I).length a ≤
        inputFactor ^ 2 * (I.demand i * I.length a) := by
  have demand := roundInstance_demand_bounds I i
  have length := roundInstance_length_bounds I a
  constructor
  · exact mul_le_mul demand.1 length.1 (I.length_nonneg a)
      ((roundInstance I).demand_pos i).le
  · calc
      _ ≤ (inputFactor * I.demand i) * (inputFactor * I.length a) :=
        mul_le_mul demand.2 length.2 ((roundInstance I).length_nonneg a)
          (mul_nonneg inputFactor_pos.le (I.demand_pos i).le)
      _ = _ := by ring

private theorem weighted_sum_bounds {A : Type} (s : Finset A) (a b f : A → ℝ) (C : ℝ)
    (bound : ∀ i ∈ s, a i ≤ b i ∧ b i ≤ C * a i)
    (nonnegative : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, a i * f i) ≤ ∑ i ∈ s, b i * f i ∧
      (∑ i ∈ s, b i * f i) ≤ C * ∑ i ∈ s, a i * f i := by
  constructor
  · exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (bound i hi).1 (nonnegative i hi)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (bound i hi).2 (nonnegative i hi)

/-- Initial rounding compares against the full real feasible domain, without
requiring rationality or a supplied optimum. -/
theorem roundInstance_realObjective_bounds (I : Instance) (f : RealFractionalSolution I)
    (feasible : RealFeasible I f) :
    realLPObjective I f ≤ realLPObjective (roundInstance I) f ∧
      realLPObjective (roundInstance I) f ≤ (inputFactor : ℝ) ^ 2 * realLPObjective I f := by
  have factor : (1 : ℝ) ≤ (inputFactor : ℝ) := by exact_mod_cast inputFactor_ge_one
  have factor0 : (0 : ℝ) ≤ (inputFactor : ℝ) := zero_le_one.trans factor
  have factorSquare : (inputFactor : ℝ) ≤ (inputFactor : ℝ) ^ 2 := by nlinarith
  have buying := weighted_sum_bounds Finset.univ
    (fun a => (I.buying a : ℝ)) (fun a => ((roundInstance I).buying a : ℝ)) f.1
    ((inputFactor : ℝ) ^ 2) (by
      intro a _
      have bound := roundInstance_buying_bounds I a
      have first : (I.buying a : ℝ) ≤ ((roundInstance I).buying a : ℝ) := by exact_mod_cast bound.1
      have last : ((roundInstance I).buying a : ℝ) ≤ (inputFactor : ℝ) * (I.buying a : ℝ) := by
        exact_mod_cast bound.2
      exact ⟨first, last.trans (mul_le_mul_of_nonneg_right factorSquare (by exact_mod_cast I.buying_nonneg a))⟩)
    (fun a _ => (feasible.1 a).1)
  have pathNonneg : ∀ p, (0 : ℝ) ≤ (I.pathLength p : ℝ) := by
    intro p
    exact_mod_cast Finset.sum_nonneg (fun a _ => I.length_nonneg a)
  have length : ∀ i,
      (∑ p, (I.pathLength p : ℝ) * f.2 i p) ≤ ∑ p, ((roundInstance I).pathLength p : ℝ) * f.2 i p ∧
      (∑ p, ((roundInstance I).pathLength p : ℝ) * f.2 i p) ≤
        (inputFactor : ℝ) * ∑ p, (I.pathLength p : ℝ) * f.2 i p := by
    intro i
    apply weighted_sum_bounds Finset.univ
    · intro p _
      exact_mod_cast roundInstance_pathLength_bounds I p
    · exact fun p _ => feasible.2.1 i p
  have rental : ∀ i,
      (I.demand i : ℝ) * (∑ p, (I.pathLength p : ℝ) * f.2 i p) ≤
        ((roundInstance I).demand i : ℝ) * (∑ p, ((roundInstance I).pathLength p : ℝ) * f.2 i p) ∧
      ((roundInstance I).demand i : ℝ) * (∑ p, ((roundInstance I).pathLength p : ℝ) * f.2 i p) ≤
        (inputFactor : ℝ) ^ 2 * ((I.demand i : ℝ) * ∑ p, (I.pathLength p : ℝ) * f.2 i p) := by
    intro i
    have demand : (I.demand i : ℝ) ≤ ((roundInstance I).demand i : ℝ) ∧
        ((roundInstance I).demand i : ℝ) ≤ (inputFactor : ℝ) * (I.demand i : ℝ) := by
      exact_mod_cast roundInstance_demand_bounds I i
    have nonneg : (0 : ℝ) ≤ ∑ p, (I.pathLength p : ℝ) * f.2 i p :=
      Finset.sum_nonneg fun p _ => mul_nonneg (pathNonneg p) (feasible.2.1 i p)
    have roundedNonneg := nonneg.trans (length i).1
    have demandNonneg : (0 : ℝ) ≤ ((roundInstance I).demand i : ℝ) := by
      exact_mod_cast (roundInstance I).demand_pos i |>.le
    constructor
    · exact mul_le_mul demand.1 (length i).1 nonneg demandNonneg
    · calc
        _ ≤ ((inputFactor : ℝ) * (I.demand i : ℝ)) *
            ((inputFactor : ℝ) * ∑ p, (I.pathLength p : ℝ) * f.2 i p) :=
          mul_le_mul demand.2 (length i).2 roundedNonneg
            (mul_nonneg factor0 (by exact_mod_cast (I.demand_pos i).le))
        _ = _ := by ring
  constructor
  · exact add_le_add buying.1 (Finset.sum_le_sum fun i _ => (rental i).1)
  · unfold realLPObjective
    rw [mul_add]
    apply add_le_add buying.2
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (rental i).2

#print axioms roundInstance_realFeasible
#print axioms roundInstance_realObjective_bounds

end BuyAtBulkTight.WordRam
