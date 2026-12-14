import BuyAtBulkTight.Solver.ThresholdInventory

set_option autoImplicit false

/-! A valid threshold preserves an actual low-cost comparator on exactly the test inventory. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Threshold
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}
variable (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ)
  (hd : ∀ i, 0 ≤ demand i) (threshold : ℝ)

include hd in
theorem connected_of_objective_le (hbound : Deletion.objective lp demand ≤ threshold) :
    Connected lp threshold := by
  intro i
  exact PricedPaths.paths_nonempty (Deletion.removeExpensive lp demand hd threshold hbound) i

def comparator (hbound : Deletion.objective lp demand ≤ threshold) :
    FinitePathLP G (Fin h) P :=
  { Deletion.removeExpensive lp demand hd threshold hbound with
    buying := retainedPrice lp threshold
    buying_nonneg := retainedPrice_nonneg lp threshold
    source_buying := retainedPrice_source lp threshold
    target_buying := retainedPrice_target lp threshold }

theorem comparator_objective (hbound : Deletion.objective lp demand ≤ threshold) :
    Deletion.objective (comparator lp demand hd threshold hbound) demand =
      Deletion.objective (Deletion.removeExpensive lp demand hd threshold hbound) demand := by
  change (∑ v, retainedPrice lp threshold v *
      (Deletion.removeExpensive lp demand hd threshold hbound).opening v) +
      fractionalRental (Deletion.removeExpensive lp demand hd threshold hbound) demand =
    (∑ v, lp.buying v * (Deletion.removeExpensive lp demand hd threshold hbound).opening v) +
      fractionalRental (Deletion.removeExpensive lp demand hd threshold hbound) demand
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  unfold retainedPrice
  by_cases hv : v ∈ Deletion.expensiveResources lp threshold
  · rw [if_pos hv, Deletion.removeExpensive_opening_zero lp demand hd threshold hbound v
      ((Deletion.mem_expensiveResources lp threshold v).mp hv)]
    simp
  · rw [if_neg hv]

theorem comparator_objective_le (hbound : Deletion.objective lp demand ≤ threshold) :
    Deletion.objective (comparator lp demand hd threshold hbound) demand ≤
      Deletion.objective lp demand := by
  rw [comparator_objective]
  exact Deletion.removeExpensive_objective lp demand hd threshold hbound

/-- The two LPs have different flows but exactly the same available graph paths,
path prices, and minimum-price selections. -/
theorem seed_comparator_totalPrice (connected : Connected lp threshold)
    (hbound : Deletion.objective lp demand ≤ threshold) (shares : Fin h → V → ℝ) :
    PricedPaths.totalPrice (seed lp threshold connected) demand shares =
      PricedPaths.totalPrice (comparator lp demand hd threshold hbound) demand shares := rfl

include hd in
theorem roundCost_le_reference (connected : Connected lp threshold)
    (hbound : Deletion.objective lp demand ≤ threshold) (eta : ℝ) (heta : 0 ≤ eta)
    (hh : 0 < h) (t : ℕ) :
    CombinatorialRun.roundCost (seed lp threshold connected) demand eta t ≤
      Deletion.objective lp demand := by
  unfold CombinatorialRun.roundCost
  rw [seed_comparator_totalPrice lp demand hd threshold connected hbound]
  apply le_trans (PricedPaths.totalPrice_le_objective
    (comparator lp demand hd threshold hbound) demand _
    (CombinatorialRun.roundShares_nonneg (seed lp threshold connected) demand eta hh heta t)
    (CombinatorialRun.roundShares_sum (seed lp threshold connected) demand eta hh heta t))
  exact comparator_objective_le lp demand hd threshold hbound

end BuyAtBulkTight.Solver.Threshold
