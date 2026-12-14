import BuyAtBulkTight.WordRam.RawBinaryInput
import BuyAtBulkTight.WordRam.RoundedInstance

/-! The original instance rounded from its supplied, possibly unreduced, binary
numerators and denominators.  The actual machine outputs determine every new
coefficient.  The comparison includes every feasible real flow. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

/-- A representation contract for the actual input arrays. -/
structure RawInstanceInput (I : Instance) where
  buying : Fin I.resourceCount → BinaryRatio
  length : Fin I.resourceCount → BinaryRatio
  demand : Fin I.requestCount → BinaryRatio
  buying_value : ∀ a, (buying a).value = I.buying a
  length_value : ∀ a, (length a).value = I.length a
  demand_value : ∀ i, (demand i).value = I.demand i

/-- Coefficients are the decoded results of the raw binary procedure. -/
def roundRawInstance (I : Instance) (data : RawInstanceInput I) : Instance where
  resourceCount := I.resourceCount
  requestCount := I.requestCount
  pathCount := I.pathCount
  allowed := I.allowed
  uses := I.uses
  buying := fun a => (data.buying a).rounded.value
  length := fun a => (data.length a).rounded.value
  demand := fun i => (data.demand i).rounded.value
  buying_nonneg := fun a => (data.buying a).rounded_nonneg
  length_nonneg := fun a => (data.length a).rounded_nonneg
  demand_pos := fun i => (data.demand i).rounded_pos (by
    rw [data.demand_value]
    exact I.demand_pos i)

def roundRawSolution (I : Instance) (data : RawInstanceInput I)
    (f : I.FractionalSolution) : (roundRawInstance I data).FractionalSolution :=
  ⟨f.opening, f.flow⟩

@[simp] theorem roundRawInstance_feasible (I : Instance) (data : RawInstanceInput I)
    (f : I.FractionalSolution) :
    (roundRawInstance I data).Feasible (roundRawSolution I data f) ↔ I.Feasible f := Iff.rfl

@[simp] theorem roundRawInstance_realFeasible (I : Instance) (data : RawInstanceInput I)
    (f : RealFractionalSolution I) :
    RealFeasible (roundRawInstance I data) f ↔ RealFeasible I f := Iff.rfl

theorem roundRawInstance_buying_bounds (I : Instance) (data : RawInstanceInput I)
    (a : Fin I.resourceCount) :
    I.buying a ≤ (roundRawInstance I data).buying a ∧
      (roundRawInstance I data).buying a ≤ inputFactor * I.buying a := by
  simpa only [roundRawInstance, data.buying_value] using (data.buying a).rounded_bounds

theorem roundRawInstance_length_bounds (I : Instance) (data : RawInstanceInput I)
    (a : Fin I.resourceCount) :
    I.length a ≤ (roundRawInstance I data).length a ∧
      (roundRawInstance I data).length a ≤ inputFactor * I.length a := by
  simpa only [roundRawInstance, data.length_value] using (data.length a).rounded_bounds

theorem roundRawInstance_demand_bounds (I : Instance) (data : RawInstanceInput I)
    (i : Fin I.requestCount) :
    I.demand i ≤ (roundRawInstance I data).demand i ∧
      (roundRawInstance I data).demand i ≤ inputFactor * I.demand i := by
  simpa only [roundRawInstance, data.demand_value] using (data.demand i).rounded_bounds

@[simp] theorem roundRawInstance_buying_zero (I : Instance) (data : RawInstanceInput I)
    (a : Fin I.resourceCount) : (roundRawInstance I data).buying a = 0 ↔ I.buying a = 0 := by
  exact (data.buying a).rounded_zero_iff.trans (by rw [data.buying_value])

@[simp] theorem roundRawInstance_length_zero (I : Instance) (data : RawInstanceInput I)
    (a : Fin I.resourceCount) : (roundRawInstance I data).length a = 0 ↔ I.length a = 0 := by
  exact (data.length a).rounded_zero_iff.trans (by rw [data.length_value])

theorem roundRawInstance_pathLength_bounds (I : Instance) (data : RawInstanceInput I)
    (p : Fin I.pathCount) :
    I.pathLength p ≤ (roundRawInstance I data).pathLength p ∧
      (roundRawInstance I data).pathLength p ≤ inputFactor * I.pathLength p := by
  constructor
  · exact Finset.sum_le_sum fun a _ => (roundRawInstance_length_bounds I data a).1
  · change (∑ a ∈ I.uses p, _) ≤ inputFactor * ∑ a ∈ I.uses p, _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (roundRawInstance_length_bounds I data a).2

/-- Each coefficient is the value decoded from the specified machine output. -/
theorem roundRawInstance_codes (I : Instance) (data : RawInstanceInput I) :
    (∀ a, (roundRawInstance I data).buying a = (Dyadic.decode18 (data.buying a).code).value) ∧
    (∀ a, (roundRawInstance I data).length a = (Dyadic.decode18 (data.length a).code).value) ∧
    (∀ i, (roundRawInstance I data).demand i = (Dyadic.decode18 (data.demand i).code).value) := by
  simp only [BinaryRatio.decode_code]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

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
theorem roundRawInstance_realObjective_bounds (I : Instance) (data : RawInstanceInput I) (f : RealFractionalSolution I)
    (feasible : RealFeasible I f) :
    realLPObjective I f ≤ realLPObjective (roundRawInstance I data) f ∧
      realLPObjective (roundRawInstance I data) f ≤ (inputFactor : ℝ) ^ 2 * realLPObjective I f := by
  have factor : (1 : ℝ) ≤ (inputFactor : ℝ) := by exact_mod_cast inputFactor_ge_one
  have factor0 : (0 : ℝ) ≤ (inputFactor : ℝ) := zero_le_one.trans factor
  have factorSquare : (inputFactor : ℝ) ≤ (inputFactor : ℝ) ^ 2 := by nlinarith
  have buying := weighted_sum_bounds Finset.univ
    (fun a => (I.buying a : ℝ)) (fun a => ((roundRawInstance I data).buying a : ℝ)) f.1
    ((inputFactor : ℝ) ^ 2) (by
      intro a _
      have bound := roundRawInstance_buying_bounds I data a
      have first : (I.buying a : ℝ) ≤ ((roundRawInstance I data).buying a : ℝ) := by exact_mod_cast bound.1
      have last : ((roundRawInstance I data).buying a : ℝ) ≤ (inputFactor : ℝ) * (I.buying a : ℝ) := by
        exact_mod_cast bound.2
      exact ⟨first, last.trans (mul_le_mul_of_nonneg_right factorSquare (by exact_mod_cast I.buying_nonneg a))⟩)
    (fun a _ => (feasible.1 a).1)
  have pathNonneg : ∀ p, (0 : ℝ) ≤ (I.pathLength p : ℝ) := by
    intro p
    exact_mod_cast Finset.sum_nonneg (fun a _ => I.length_nonneg a)
  have length : ∀ i,
      (∑ p, (I.pathLength p : ℝ) * f.2 i p) ≤ ∑ p, ((roundRawInstance I data).pathLength p : ℝ) * f.2 i p ∧
      (∑ p, ((roundRawInstance I data).pathLength p : ℝ) * f.2 i p) ≤
        (inputFactor : ℝ) * ∑ p, (I.pathLength p : ℝ) * f.2 i p := by
    intro i
    apply weighted_sum_bounds Finset.univ
    · intro p _
      exact_mod_cast roundRawInstance_pathLength_bounds I data p
    · exact fun p _ => feasible.2.1 i p
  have rental : ∀ i,
      (I.demand i : ℝ) * (∑ p, (I.pathLength p : ℝ) * f.2 i p) ≤
        ((roundRawInstance I data).demand i : ℝ) * (∑ p, ((roundRawInstance I data).pathLength p : ℝ) * f.2 i p) ∧
      ((roundRawInstance I data).demand i : ℝ) * (∑ p, ((roundRawInstance I data).pathLength p : ℝ) * f.2 i p) ≤
        (inputFactor : ℝ) ^ 2 * ((I.demand i : ℝ) * ∑ p, (I.pathLength p : ℝ) * f.2 i p) := by
    intro i
    have demand : (I.demand i : ℝ) ≤ ((roundRawInstance I data).demand i : ℝ) ∧
        ((roundRawInstance I data).demand i : ℝ) ≤ (inputFactor : ℝ) * (I.demand i : ℝ) := by
      exact_mod_cast roundRawInstance_demand_bounds I data i
    have nonneg : (0 : ℝ) ≤ ∑ p, (I.pathLength p : ℝ) * f.2 i p :=
      Finset.sum_nonneg fun p _ => mul_nonneg (pathNonneg p) (feasible.2.1 i p)
    have roundedNonneg := nonneg.trans (length i).1
    have demandNonneg : (0 : ℝ) ≤ ((roundRawInstance I data).demand i : ℝ) := by
      exact_mod_cast (roundRawInstance I data).demand_pos i |>.le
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

#print axioms roundRawInstance_realObjective_bounds
#print axioms roundRawInstance_codes

end BuyAtBulkTight.WordRam
