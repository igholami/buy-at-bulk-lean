import BuyAtBulkTight.Execution.RationalPathCosts
import BuyAtBulkTight.Rounding.NodeWalks
import Mathlib.Data.Rat.BigOperators

/-!
# The scanned rational path records are graph-walk costs

For a graph on the actual resource-array indices, the producer's numerator and
denominator describe exactly the node-weighted graph walk, counting every
occurrence and both endpoints. The general encoding form states only the
representation relation of the resource-price array; it does not assume an
already-computed path cost.
-/

namespace BuyAtBulkTight.Execution.ExactRational

theorem resourcePathFraction_walkCost (prices : List Fraction)
    {G : SimpleGraph (Fin prices.length)} {s t : Fin prices.length} (path : G.Walk s t) :
    ((resourcePathFraction prices (path.support.map Fin.val)).value : ℝ) =
      BuyAtBulkTight.Rounding.walkCost (fun v => ((prices[v.val]).value : ℝ)) path := by
  have hvalid : ∀ i ∈ path.support.map Fin.val, i < prices.length := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact v.isLt
  rw [resourcePathFraction_value prices _ hvalid, Rat.cast_list_sum]
  simp only [BuyAtBulkTight.Rounding.walkCost, BuyAtBulkTight.Packing.listCost, List.map_map,
    Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  rw [List.getD_eq_getElem prices default v.isLt]

theorem resourcePathFraction_walkCost_encoding {V : Type*} (prices : List Fraction)
    (encode : V → Nat) (cost : V → ℚ)
    (hvalid : ∀ v, encode v < prices.length)
    (hprices : ∀ v, (prices.getD (encode v) default).value = cost v)
    {G : SimpleGraph V} {s t : V} (path : G.Walk s t) :
    ((resourcePathFraction prices (path.support.map encode)).value : ℝ) =
      BuyAtBulkTight.Rounding.walkCost (fun v => (cost v : ℝ)) path := by
  have hi : ∀ i ∈ path.support.map encode, i < prices.length := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact hvalid v
  rw [resourcePathFraction_value prices _ hi, Rat.cast_list_sum]
  simp only [BuyAtBulkTight.Rounding.walkCost, BuyAtBulkTight.Packing.listCost, List.map_map,
    Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  rw [hprices v]

end BuyAtBulkTight.Execution.ExactRational
