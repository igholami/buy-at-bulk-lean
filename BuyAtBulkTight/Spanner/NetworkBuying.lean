import BuyAtBulkTight.Spanner.NetworkSupport

set_option autoImplicit false

/-! # Buying cost of the actual links selected throughout a ball -/

namespace BuyAtBulkTight.Spanner.LayerNetwork
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) {threshold : ℝ}

def setCost (price : Link → ℝ) (selected : Finset Link) : ℝ := ∑ link ∈ selected, price link

private theorem union_cost_le [DecidableEq Link] (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link)
    (first second : Finset Link) :
    setCost price (first ∪ second) ≤ setCost price first + setCost price second := by
  have identity := Finset.sum_union_inter (s₁ := first) (s₂ := second) (f := price)
  have positive : 0 ≤ ∑ link ∈ first ∩ second, price link := Finset.sum_nonneg (fun link _ => nonneg link)
  dsimp only [setCost]
  linarith

noncomputable def ordinaryBudget : ℕ → ℕ → ℝ
  | 0, _ => 0
  | fuel + 1, depth => ordinaryBudget fuel (depth + 1) + ∑ i, (network.layer depth).plans.activity i

noncomputable def exitBudget (price : Link → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | fuel + 1, depth => setCost price (network.layer depth).preselected + exitBudget price fuel (depth + 1)

noncomputable def budgetSum (budget : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | fuel + 1, depth => budget depth + budgetSum budget fuel (depth + 1)

theorem spent_le (fuel depth : ℕ) :
    network.spent (threshold := threshold) fuel depth ≤ network.ordinaryBudget fuel depth := by
  induction fuel generalizing depth with
  | zero => rfl
  | succ fuel ih =>
      have current : (network.stageResult (threshold := threshold) fuel depth).spent ≤
          ∑ i, (network.layer depth).plans.activity i := LayerSweep.result_budget _ _ _
      exact add_le_add (ih (depth + 1)) current

theorem bought_cost_le (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link)
    (compatible : ∀ depth, (network.layer depth).plans.price = price) (fuel depth : ℕ) :
    setCost price (network.bought (threshold := threshold) fuel depth) ≤
      network.spent (threshold := threshold) fuel depth := by
  classical
  induction fuel generalizing depth with
  | zero => simp [bought, spent, setCost]
  | succ fuel ih =>
      let state := network.stageResult (threshold := threshold) fuel depth
      have current := state.selected_additional_cost_le ∅
      simp only [SweepState.additionalCost, SweepState.selected, Finset.empty_union,
        Finset.sdiff_empty] at current
      rw [compatible depth] at current
      exact (union_cost_le price nonneg _ _).trans (add_le_add (ih (depth + 1)) current)

theorem preselected_cost_le (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link) (fuel depth : ℕ) :
    setCost price (network.preselected fuel depth) ≤ network.exitBudget price fuel depth := by
  classical
  induction fuel generalizing depth with
  | zero => simp [preselected, exitBudget, setCost]
  | succ fuel ih =>
      exact (union_cost_le price nonneg _ _).trans (add_le_add (le_refl _) (ih (depth + 1)))

theorem selected_cost_le (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link)
    (compatible : ∀ depth, (network.layer depth).plans.price = price) (fuel depth : ℕ) :
    setCost price (network.selected (threshold := threshold) fuel depth) ≤
      network.exitBudget price fuel depth + network.ordinaryBudget fuel depth := by
  classical
  exact (union_cost_le price nonneg _ _).trans (add_le_add
    (network.preselected_cost_le price nonneg fuel depth)
    ((network.bought_cost_le price nonneg compatible fuel depth).trans (network.spent_le fuel depth)))

theorem selected_cost_le_of_layerBudget (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link)
    (compatible : ∀ depth, (network.layer depth).plans.price = price)
    (budget : ℕ → ℝ)
    (layer_bound : ∀ depth, setCost price (network.layer depth).preselected +
      (∑ i, (network.layer depth).plans.activity i) ≤ budget depth) (fuel depth : ℕ) :
    setCost price (network.selected (threshold := threshold) fuel depth) ≤ budgetSum budget fuel depth := by
  apply (network.selected_cost_le price nonneg compatible fuel depth).trans
  induction fuel generalizing depth with
  | zero => simp [exitBudget, ordinaryBudget, budgetSum]
  | succ fuel ih =>
      have deeper := ih (depth + 1)
      have current := layer_bound depth
      simp only [exitBudget, ordinaryBudget, budgetSum]
      linarith

end BuyAtBulkTight.Spanner.LayerNetwork
