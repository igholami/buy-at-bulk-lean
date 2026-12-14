import BuyAtBulkTight.Tradeoff.BatchNetworkSupport

set_option autoImplicit false

namespace BuyAtBulkTight.Tradeoff.BatchNetwork
open Spanner Spanner.LayerNetwork
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) (g : ℝ) (hg : 1 < g)

private theorem union_cost_le [DecidableEq Link] (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link)
    (first second : Finset Link) :
    setCost price (first ∪ second) ≤ setCost price first + setCost price second := by
  have identity := Finset.sum_union_inter (s₁ := first) (s₂ := second) (f := price)
  have positive : 0 ≤ ∑ link ∈ first ∩ second, price link := Finset.sum_nonneg (fun link _ => nonneg link)
  dsimp only [setCost]
  linarith

theorem spent_le (fuel depth : ℕ) :
    spent network g hg fuel depth ≤ g^2*network.ordinaryBudget fuel depth := by
  induction fuel generalizing depth with
  | zero => simp [spent, ordinaryBudget]
  | succ fuel ih =>
    have current : (stageResult network g hg fuel depth).spent ≤
        g^2*(∑ i, (network.layer depth).plans.activity i) := BatchLayer.result_budget _ _ _ _ _
    have h := add_le_add (ih (depth+1)) current
    simpa only [spent, ordinaryBudget, mul_add] using h

theorem bought_cost_le (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link)
    (compatible : ∀ depth, (network.layer depth).plans.price = price) (fuel depth : ℕ) :
    setCost price (bought network g hg fuel depth) ≤ spent network g hg fuel depth := by
  classical
  induction fuel generalizing depth with
  | zero => simp [bought, spent, setCost]
  | succ fuel ih =>
    let state := stageResult network g hg fuel depth
    have current := state.selected_additional_cost_le ∅
    simp only [SweepState.additionalCost, SweepState.selected, Finset.empty_union,
      Finset.sdiff_empty] at current
    rw [compatible depth] at current
    exact (union_cost_le price nonneg _ _).trans (add_le_add (ih (depth+1)) current)

theorem selected_cost_le (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link)
    (compatible : ∀ depth, (network.layer depth).plans.price = price) (fuel depth : ℕ) :
    setCost price (selected network g hg fuel depth) ≤
      network.exitBudget price fuel depth + g^2*network.ordinaryBudget fuel depth := by
  classical
  exact (union_cost_le price nonneg _ _).trans (add_le_add
    (network.preselected_cost_le price nonneg fuel depth)
    ((bought_cost_le network g hg price nonneg compatible fuel depth).trans (spent_le network g hg fuel depth)))

theorem selected_cost_le_of_layerBudget (price : Link → ℝ) (nonneg : ∀ link, 0 ≤ price link)
    (compatible : ∀ depth, (network.layer depth).plans.price = price)
    (budget : ℕ → ℝ)
    (layer_bound : ∀ depth, setCost price (network.layer depth).preselected +
      g^2*(∑ i, (network.layer depth).plans.activity i) ≤ budget depth) (fuel depth : ℕ) :
    setCost price (selected network g hg fuel depth) ≤ budgetSum budget fuel depth := by
  apply (selected_cost_le network g hg price nonneg compatible fuel depth).trans
  induction fuel generalizing depth with
  | zero => simp [exitBudget, ordinaryBudget, budgetSum]
  | succ fuel ih =>
    have deeper := ih (depth+1)
    have current := layer_bound depth
    simp only [exitBudget, ordinaryBudget, budgetSum]
    nlinarith

#print axioms selected_cost_le_of_layerBudget

end BuyAtBulkTight.Tradeoff.BatchNetwork
