import BuyAtBulk.EdgeOnlyGap.Items.EdgeOnlyInstance
import BuyAtBulk.EdgeOnlyGap.Items.LPObjective
import BuyAtBulk.EdgeOnlyGap.Items.IntegralObjective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Positive perturbation of every zero physical-edge coefficient

Each zero price or rental coefficient is replaced by `ε`. The same graph
and all its simple paths are retained. Integral cost can only increase;
for a feasible unit-demand fractional solution the extra cost is at most
`(h+1)*r*ε`. This deliberately uses the number of represented edges as a
uniform bound on path size, and applies also to the private pendant edges.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.PositivePerturbation
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def price (ε p : ℚ) : ℚ := if p = 0 then ε else p

theorem price_positive {ε p : ℚ} (hε : 0 < ε) (hp : 0 ≤ p) :
    0 < price ε p := by
  unfold price
  split_ifs with zero
  · exact hε
  · exact lt_of_le_of_ne hp (Ne.symm zero)

theorem price_le {ε p : ℚ} (hε : 0 ≤ ε) : p ≤ price ε p := by
  unfold price
  split_ifs with zero
  · simpa [zero] using hε
  · exact le_rfl

theorem price_upper {ε p : ℚ} (hε : 0 ≤ ε) : price ε p ≤ p + ε := by
  unfold price
  split_ifs with zero
  · simp [zero]
  · linarith

variable (D : GraphData) (ε : ℚ) (hε : 0 < ε)

abbrev graphData : GraphData := {
  D with
  buying := fun a => price ε (D.buying a)
  length := fun a => price ε (D.length a)
  buying_nonneg := fun a => (price_positive hε (D.buying_nonneg a)).le
  length_nonneg := fun a => (price_positive hε (D.length_nonneg a)).le }

theorem positive_coefficients :
    (∀ a, 0 < (graphData D ε hε).buying a) ∧
      (∀ a, 0 < (graphData D ε hε).length a) :=
  ⟨fun a => price_positive hε (D.buying_nonneg a),
    fun a => price_positive hε (D.length_nonneg a)⟩

theorem edgeOnly (hedge : EdgeOnlyInstance D) : EdgeOnlyInstance (graphData D ε hε) := hedge

@[simp] theorem decode_eq (p : Fin D.toInstance.pathCount) :
    (graphData D ε hε).decode p = D.decode p := rfl

@[simp] theorem pathResources_eq (p : D.TaggedPath) :
    (graphData D ε hε).pathResources p = D.pathResources p := by
  ext a
  simp only [GraphData.pathResources, graphData, Finset.mem_filter, Finset.mem_univ, true_and]
  cases D.location a <;> rfl

@[simp] theorem uses_eq (p : Fin D.toInstance.pathCount) :
    (graphData D ε hε).toInstance.uses p = D.toInstance.uses p := by
  change (graphData D ε hε).pathResources ((graphData D ε hε).decode p) = _
  rw [pathResources_eq, decode_eq]

def fractional (f : D.toInstance.FractionalSolution) :
    (graphData D ε hε).toInstance.FractionalSolution := ⟨f.opening, f.flow⟩

theorem fractional_feasible (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :
    (graphData D ε hε).toInstance.Feasible (fractional D ε hε f) := by
  unfold Instance.Feasible Instance.resourceFlow at hf ⊢
  simpa only [fractional, pathResources_eq, decode_eq] using hf

theorem pathLength_lower (p : Fin D.toInstance.pathCount) :
    D.toInstance.pathLength p ≤ (graphData D ε hε).toInstance.pathLength p := by
  unfold Instance.pathLength
  rw [uses_eq]
  apply Finset.sum_le_sum
  exact fun a _ => price_le hε.le

theorem pathLength_upper (p : Fin D.toInstance.pathCount) :
    (graphData D ε hε).toInstance.pathLength p ≤
      D.toInstance.pathLength p + (D.resourceCount : ℚ) * ε := by
  change (∑ a ∈ (graphData D ε hε).toInstance.uses p, price ε (D.length a)) ≤ _
  rw [uses_eq]
  calc
    _ ≤ ∑ a ∈ D.toInstance.uses p, (D.length a + ε) :=
      Finset.sum_le_sum fun a _ => price_upper hε.le
    _ = D.toInstance.pathLength p + ((D.toInstance.uses p).card : ℚ) * ε := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      have card : (D.toInstance.uses p).card ≤ D.resourceCount :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      have cardQ : ((D.toInstance.uses p).card : ℚ) ≤ (D.resourceCount : ℚ) := by
        exact_mod_cast card
      linarith [mul_le_mul_of_nonneg_right cardQ hε.le]

theorem fractional_buyingCost_upper (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) :
    (graphData D ε hε).toInstance.buyingCost (fractional D ε hε f) ≤
      D.toInstance.buyingCost f + (D.resourceCount : ℚ) * ε := by
  calc
    _ ≤ ∑ a, (D.buying a * f.opening a + ε) := by
      apply Finset.sum_le_sum
      intro a _
      have upper := price_upper (p := D.buying a) hε.le
      have mult := mul_le_mul_of_nonneg_right upper (hf.1 a).1
      change price ε (D.buying a) * f.opening a ≤ _
      nlinarith [(hf.1 a).2]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rfl

theorem fractionalLength_upper (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) :
    (graphData D ε hε).toInstance.fractionalLength (fractional D ε hε f) i ≤
      D.toInstance.fractionalLength f i + (D.resourceCount : ℚ) * ε := by
  calc
    _ ≤ ∑ p, (D.toInstance.pathLength p * f.flow i p +
        (D.resourceCount : ℚ) * ε * f.flow i p) := by
      apply Finset.sum_le_sum
      intro p _
      have mult := mul_le_mul_of_nonneg_right (pathLength_upper D ε hε p) (hf.2.1 i p)
      simpa only [add_mul, fractional] using mult
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf.2.2.2.1 i, mul_one]
      rfl

theorem fractional_rentalCost_upper (unit : ∀ i, D.demand i = 1)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :
    (graphData D ε hε).toInstance.rentalCost (fractional D ε hε f) ≤
      D.toInstance.rentalCost f + (D.requestCount : ℚ) * D.resourceCount * ε := by
  change (∑ i, D.demand i * (graphData D ε hε).toInstance.fractionalLength
    (fractional D ε hε f) i) ≤ (∑ i, D.demand i * D.toInstance.fractionalLength f i) + _
  simp only [unit, one_mul]
  calc
    _ ≤ ∑ i, (D.toInstance.fractionalLength f i + (D.resourceCount : ℚ) * ε) :=
      Finset.sum_le_sum fun i _ => fractionalLength_upper D ε hε f hf i
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem fractional_objective_upper (unit : ∀ i, D.demand i = 1)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :
    lpObjective (graphData D ε hε).toInstance (fractional D ε hε f) ≤
      lpObjective D.toInstance f + ((D.requestCount : ℚ) + 1) * D.resourceCount * ε := by
  have buying := fractional_buyingCost_upper D ε hε f hf
  have rental := fractional_rentalCost_upper D ε hε unit f hf
  unfold lpObjective
  linarith

theorem fractional_objective_lower (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) :
    lpObjective D.toInstance f ≤
      lpObjective (graphData D ε hε).toInstance (fractional D ε hε f) := by
  apply add_le_add
  · apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_right (price_le hε.le) (hf.1 a).1
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (D.demand_pos i).le
    apply Finset.sum_le_sum
    intro p _
    exact mul_le_mul_of_nonneg_right (pathLength_lower D ε hε p) (hf.2.1 i p)

def restrict (r : (graphData D ε hε).toInstance.IntegralRouting) :
    D.toInstance.IntegralRouting := ⟨r.path, r.allowed_path⟩

theorem integral_buyingCost_lower (r : (graphData D ε hε).toInstance.IntegralRouting) :
    D.toInstance.integralBuyingCost (restrict D ε hε r) ≤
      (graphData D ε hε).toInstance.integralBuyingCost r := by
  have used : (graphData D ε hε).toInstance.usedResources r =
      D.toInstance.usedResources (restrict D ε hε r) := by
    simp only [Instance.usedResources, pathResources_eq, decode_eq, restrict]
  unfold Instance.integralBuyingCost
  rw [used]
  apply Finset.sum_le_sum
  exact fun a _ => price_le hε.le

theorem integral_rentalCost_lower (r : (graphData D ε hε).toInstance.IntegralRouting) :
    D.toInstance.integralRentalCost (restrict D ε hε r) ≤
      (graphData D ε hε).toInstance.integralRentalCost r := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pathLength_lower D ε hε (r.path i)) (D.demand_pos i).le

theorem integral_objective_lower (r : (graphData D ε hε).toInstance.IntegralRouting) :
    integralObjective D.toInstance (restrict D ε hε r) ≤
      integralObjective (graphData D ε hε).toInstance r :=
  add_le_add (integral_buyingCost_lower D ε hε r) (integral_rentalCost_lower D ε hε r)

/-- The positive perturbation preserves a universal gap up to a factor two
when its proved extra cost is at most one and the old witness costs at least one. -/
theorem gap_transfer (unit : ∀ i, D.demand i = 1)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (atLeastOne : 1 ≤ lpObjective D.toInstance f)
    (extra : ((D.requestCount : ℚ)+1)*D.resourceCount*ε ≤ 1)
    (γ : ℚ) (nonneg : 0 ≤ γ)
    (gap : ∀ r : D.toInstance.IntegralRouting,
      γ * lpObjective D.toInstance f ≤ integralObjective D.toInstance r) :
    ∃ g : (graphData D ε hε).toInstance.FractionalSolution,
      (graphData D ε hε).toInstance.Feasible g ∧
      1 ≤ lpObjective (graphData D ε hε).toInstance g ∧
      ∀ r : (graphData D ε hε).toInstance.IntegralRouting,
        (γ/2) * lpObjective (graphData D ε hε).toInstance g ≤
          integralObjective (graphData D ε hε).toInstance r := by
  let g := fractional D ε hε f
  have upper := fractional_objective_upper D ε hε unit f hf
  have doubled : lpObjective (graphData D ε hε).toInstance g ≤ 2*lpObjective D.toInstance f := by
    linarith
  refine ⟨g, fractional_feasible D ε hε f hf,
    atLeastOne.trans (fractional_objective_lower D ε hε f hf), ?_⟩
  intro r
  calc
    _ ≤ (γ/2) * (2*lpObjective D.toInstance f) :=
      mul_le_mul_of_nonneg_left doubled (div_nonneg nonneg (by norm_num))
    _ = γ * lpObjective D.toInstance f := by ring
    _ ≤ integralObjective D.toInstance (restrict D ε hε r) := gap _
    _ ≤ _ := integral_objective_lower D ε hε r

end BuyAtBulkTight.LowerBound.PositivePerturbation

#print axioms BuyAtBulkTight.LowerBound.PositivePerturbation.fractional_objective_upper
#print axioms BuyAtBulkTight.LowerBound.PositivePerturbation.integral_objective_lower
