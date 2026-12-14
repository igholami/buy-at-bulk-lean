import BuyAtBulkTight.LowerBound.CompleteEdgeGraph
import BuyAtBulk.EdgeOnlyGap.Items.LPObjective
import BuyAtBulk.EdgeOnlyGap.Items.IntegralObjective

/-! Adding the omitted free physical edges preserves the exhibited fractional
cost and every integral routing's cost. This is the bridge needed before
replication and a positive perturbation of every physical edge. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.EdgeGap
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

private theorem sum_finset_as_univ {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℚ) :
    (∑ a ∈ s, f a) = ∑ a, if a ∈ s then f a else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp

variable (m u q : ℕ) (hq : 0 < q)

def completedSolution (f : (graphData m u q hq).toInstance.FractionalSolution) :
    (completeGraphData m u q hq).toInstance.FractionalSolution where
  opening a := match (fullResourceCode m u).symm a with
    | .inl b => f.opening (resourceCode m u b)
    | .inr _ => 1
  flow := f.flow

@[simp] theorem completedSolution_old_opening
    (f : (graphData m u q hq).toInstance.FractionalSolution)
    (a : Fin (Fintype.card (Resource m u))) :
    (completedSolution m u q hq f).opening (completedOldResource a) = f.opening a := by
  simp [completedSolution, completedOldResource]

@[simp] theorem completedSolution_free_opening
    (f : (graphData m u q hq).toInstance.FractionalSolution) (ic : Request m × Choice u) :
    (completedSolution m u q hq f).opening (completedFreeResource ic) = 1 := by
  simp [completedSolution, completedFreeResource]

theorem completedSolution_old_resourceFlow
    (f : (graphData m u q hq).toInstance.FractionalSolution)
    (i : Fin (Fintype.card (Request m))) (a : Fin (Fintype.card (Resource m u))) :
    (completeGraphData m u q hq).toInstance.resourceFlow (completedSolution m u q hq f)
      i (completedOldResource a) = (graphData m u q hq).toInstance.resourceFlow f i a := by
  classical
  unfold Instance.resourceFlow
  apply Finset.sum_congr rfl
  intro p _
  have equivalent := completedOldResource_uses m u q hq p a
  by_cases belongs : a ∈ (graphData m u q hq).toInstance.uses p
  · have newer := equivalent.mpr belongs
    rw [ite_eq_left newer, ite_eq_left belongs]
    rfl
  · have newer := not_congr equivalent |>.mpr belongs
    rw [ite_eq_right newer, ite_eq_right belongs]

theorem completedSolution_feasible
    (f : (graphData m u q hq).toInstance.FractionalSolution)
    (feasible : (graphData m u q hq).toInstance.Feasible f) :
    (completeGraphData m u q hq).toInstance.Feasible (completedSolution m u q hq f) := by
  classical
  refine ⟨?_, feasible.2.1, feasible.2.2.1, feasible.2.2.2.1, ?_⟩
  · intro a
    rcases completedResource_cases a with ⟨b, rfl⟩ | ⟨ic, rfl⟩
    · simpa only [completedSolution_old_opening] using feasible.1 b
    · simp
  · intro i a
    rcases completedResource_cases a with ⟨b, rfl⟩ | ⟨ic, rfl⟩
    · simpa only [completedSolution_old_resourceFlow, completedSolution_old_opening]
        using feasible.2.2.2.2 i b
    · rw [completedSolution_free_opening]
      calc
        _ ≤ ∑ p, f.flow i p := by
          apply Finset.sum_le_sum
          intro p _
          by_cases belongs : completedFreeResource ic ∈
              (completeGraphData m u q hq).toInstance.uses p
          · simp [belongs, completedSolution]
          · simpa [belongs, completedSolution] using feasible.2.1 i p
        _ = 1 := feasible.2.2.2.1 i

theorem completedSolution_buyingCost
    (f : (graphData m u q hq).toInstance.FractionalSolution) :
    (completeGraphData m u q hq).toInstance.buyingCost (completedSolution m u q hq f) =
      (graphData m u q hq).toInstance.buyingCost f := by
  unfold Instance.buyingCost
  rw [sum_completedResources]
  simp [completedOldResource, completedFreeResource, completedSolution,
    completeGraphData, graphData]

theorem completeGraphData_pathLength
    (p : Fin (graphData m u q hq).toInstance.pathCount) :
    (completeGraphData m u q hq).toInstance.pathLength p =
      (graphData m u q hq).toInstance.pathLength p := by
  classical
  unfold Instance.pathLength
  conv_lhs => rw [sum_finset_as_univ]
  conv_rhs => rw [sum_finset_as_univ]
  rw [sum_completedResources]
  have free : (∑ ic, if completedFreeResource ic ∈ (completeGraphData m u q hq).toInstance.uses p
      then (completeGraphData m u q hq).toInstance.length (completedFreeResource ic) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro ic _
    simp [completeGraphData, completedFreeResource]
  rw [free, add_zero]
  apply Finset.sum_congr rfl
  intro a _
  have equivalent := completedOldResource_uses m u q hq p a
  by_cases belongs : a ∈ (graphData m u q hq).toInstance.uses p
  · have newer := equivalent.mpr belongs
    rw [ite_eq_left newer, ite_eq_left belongs]
    exact completedOldResource_length m u q hq a
  · have newer := not_congr equivalent |>.mpr belongs
    rw [ite_eq_right newer, ite_eq_right belongs]

theorem completedSolution_objective
    (f : (graphData m u q hq).toInstance.FractionalSolution) :
    lpObjective (completeGraphData m u q hq).toInstance (completedSolution m u q hq f) =
      lpObjective (graphData m u q hq).toInstance f := by
  unfold lpObjective
  rw [completedSolution_buyingCost]
  congr 1
  unfold Instance.rentalCost Instance.fractionalLength
  simp only [completeGraphData_pathLength, completedSolution]

def forgetCompletedRouting (r : (completeGraphData m u q hq).toInstance.IntegralRouting) :
    (graphData m u q hq).toInstance.IntegralRouting := ⟨r.path, r.allowed_path⟩

theorem completedOldResource_used
    (r : (completeGraphData m u q hq).toInstance.IntegralRouting)
    (a : Fin (Fintype.card (Resource m u))) :
    completedOldResource a ∈ (completeGraphData m u q hq).toInstance.usedResources r ↔
      a ∈ (graphData m u q hq).toInstance.usedResources (forgetCompletedRouting m u q hq r) := by
  classical
  simp only [Instance.usedResources, Finset.mem_biUnion, Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  exact completedOldResource_uses m u q hq (r.path i) a

theorem forgetCompletedRouting_buyingCost
    (r : (completeGraphData m u q hq).toInstance.IntegralRouting) :
    (completeGraphData m u q hq).toInstance.integralBuyingCost r =
      (graphData m u q hq).toInstance.integralBuyingCost (forgetCompletedRouting m u q hq r) := by
  classical
  unfold Instance.integralBuyingCost
  conv_lhs => rw [sum_finset_as_univ]
  conv_rhs => rw [sum_finset_as_univ]
  rw [sum_completedResources]
  have free : (∑ ic, if completedFreeResource ic ∈ (completeGraphData m u q hq).toInstance.usedResources r
      then (completeGraphData m u q hq).toInstance.buying (completedFreeResource ic) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro ic _
    simp [completeGraphData, completedFreeResource]
  rw [free, add_zero]
  apply Finset.sum_congr rfl
  intro a _
  have equivalent := completedOldResource_used m u q hq r a
  by_cases belongs : a ∈ (graphData m u q hq).toInstance.usedResources
      (forgetCompletedRouting m u q hq r)
  · have newer := equivalent.mpr belongs
    rw [ite_eq_left newer, ite_eq_left belongs]
    exact completedOldResource_buying m u q hq a
  · have newer := not_congr equivalent |>.mpr belongs
    rw [ite_eq_right newer, ite_eq_right belongs]

theorem forgetCompletedRouting_objective
    (r : (completeGraphData m u q hq).toInstance.IntegralRouting) :
    integralObjective (completeGraphData m u q hq).toInstance r =
      integralObjective (graphData m u q hq).toInstance (forgetCompletedRouting m u q hq r) := by
  unfold integralObjective
  rw [forgetCompletedRouting_buyingCost]
  congr 1
  unfold Instance.integralRentalCost
  simp only [completeGraphData_pathLength, forgetCompletedRouting]

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.completedSolution_feasible
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.completedSolution_objective
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.forgetCompletedRouting_objective
