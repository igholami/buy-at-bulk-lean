import BuyAtBulkTight.Solver.SequentialDeletionBuying
import BuyAtBulkTight.Solver.SequentialNaturalLP

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
The bounded-cost deletion conclusions in the original natural LP over
all real path flows. Optimal support avoidance follows from the actual
deletion constructions, rather than being assumed of the minimizer.
-/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.NaturalLP
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators
variable (I : Instance)

theorem optimal_support_bounds (f : RealFractionalSolution I) (hf : RealFeasible I f)
    (optimal : ∀ g, RealFeasible I g → realLPObjective I f ≤ realLPObjective I g)
    (threshold : ℝ) (bound : realLPObjective I f ≤ threshold)
    (i : Fin I.requestCount) (p : Fin I.pathCount) (positive : 0 < f.2 i p) :
    ∀ v ∈ I.uses p, (I.buying v : ℝ) ≤ threshold ∧
      (I.demand i : ℝ)*(I.length v : ℝ) ≤ threshold := by
  classical
  letI : ∀ i, Nonempty (Allowed I i) := fun i => allowed_nonempty I f hf i
  have minimum := (minimum_iff I f hf).mp optimal
  have cost_bound : (toRouting I f hf).cost ≤ threshold := by
    rw [toRouting_cost]
    exact bound
  have allowed : I.allowed i p = true := by
    cases he : I.allowed i p
    · have zero := hf.2.2.1 i p he
      rw [zero] at positive
      exact False.elim ((lt_irrefl 0) positive)
    · rfl
  let q : Allowed I i := ⟨p,allowed⟩
  intro v member
  constructor
  · exact (system I).optimal_buying_path_bound (toRouting I f hf) minimum threshold cost_bound
      i q positive v member
  · exact (system I).optimal_rental_path_bound (toRouting I f hf) minimum threshold cost_bound
      i q positive v member

theorem optimal_expensive_opening_zero (f : RealFractionalSolution I) (hf : RealFeasible I f)
    (optimal : ∀ g, RealFeasible I g → realLPObjective I f ≤ realLPObjective I g)
    (threshold : ℝ) (bound : realLPObjective I f ≤ threshold)
    (v : Fin I.resourceCount) (expensive : threshold < (I.buying v : ℝ)) : f.1 v = 0 := by
  classical
  letI : ∀ i, Nonempty (Allowed I i) := fun i => allowed_nonempty I f hf i
  have minimum := (minimum_iff I f hf).mp optimal
  apply (system I).optimal_buying_opening_zero (toRouting I f hf) minimum v
  change (toRouting I f hf).cost < (I.buying v : ℝ)
  rw [toRouting_cost]
  exact bound.trans_lt expensive

theorem optimal_expensive_rental_load_zero (f : RealFractionalSolution I)
    (hf : RealFeasible I f)
    (optimal : ∀ g, RealFeasible I g → realLPObjective I f ≤ realLPObjective I g)
    (threshold : ℝ) (bound : realLPObjective I f ≤ threshold)
    (i : Fin I.requestCount) (v : Fin I.resourceCount)
    (expensive : threshold < (I.demand i : ℝ)*(I.length v : ℝ)) :
    (∑ p, if v ∈ I.uses p then f.2 i p else 0) = 0 := by
  classical
  letI : ∀ i, Nonempty (Allowed I i) := fun i => allowed_nonempty I f hf i
  have minimum := (minimum_iff I f hf).mp optimal
  have cost_bound : (toRouting I f hf).cost < (system I).rental i v := by
    rw [toRouting_cost]
    exact bound.trans_lt expensive
  have zero := (system I).optimal_rental_load_zero (toRouting I f hf) minimum i v cost_bound
  have equal := toReal_load I (toRouting I f hf) i v
  rw [toReal_toRouting] at equal
  exact equal.trans zero

/-- In the paper use threshold = hL. Both resource deletions preserve the
entire support of this original optimum, with no support premise. -/
theorem optimal_bounded_support (f : RealFractionalSolution I) (hf : RealFeasible I f)
    (optimal : ∀ g, RealFeasible I g → realLPObjective I f ≤ realLPObjective I g)
    (threshold : ℝ) (bound : realLPObjective I f ≤ threshold) :
    (∀ v, threshold < (I.buying v : ℝ) → f.1 v = 0) ∧
      (∀ i v, threshold < (I.demand i : ℝ)*(I.length v : ℝ) →
        (∑ p, if v ∈ I.uses p then f.2 i p else 0) = 0) ∧
      (∀ i p, 0 < f.2 i p → ∀ v ∈ I.uses p,
        (I.buying v : ℝ) ≤ threshold ∧ (I.demand i : ℝ)*(I.length v : ℝ) ≤ threshold) :=
  ⟨optimal_expensive_opening_zero I f hf optimal threshold bound,
    optimal_expensive_rental_load_zero I f hf optimal threshold bound,
    optimal_support_bounds I f hf optimal threshold bound⟩

#print axioms optimal_bounded_support

end BuyAtBulkTight.Solver.Sequential.NaturalLP
