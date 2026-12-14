import BuyAtBulkTight.LowerBound.CompleteEdgeTransport
import BuyAtBulkTight.LowerBound.RequestReplication
import BuyAtBulkTight.LowerBound.UnitReplicationLogs
import BuyAtBulk.EdgeOnlyGap.Items.EdgeOnlyInstance

/-! The actual unit-demand copy family of Corollary 14, on the completed
physical graph. All costs and arbitrary integral routings are transported
through the proved replication map. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.EdgeGap
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

def unitCopies (m q : ℕ) (i : Fin (Fintype.card (Request m))) : ℕ :=
  copyCount q ((requestCode m).symm i)

theorem unitCopies_positive (m q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) : 0 < unitCopies m q i :=
  copyCount_positive hq _

theorem unitCopies_demand (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) :
    (unitCopies m q i : ℚ) = (q : ℚ)^m * (completeGraphData m u q hq).demand i :=
  copyCount_demand hq _

abbrev replicatedGraphData (m u q : ℕ) (hq : 0 < q) : GraphData :=
  RequestReplication.graphData (completeGraphData m u q hq).toInstance
    (unitCopies m q) ((q : ℚ)^m) (by positivity)
    (completeGraphData m u q hq).realization

theorem replicated_requestCount (m u q : ℕ) (hq : 0 < q) :
    (replicatedGraphData m u q hq).requestCount = unitRequestCount m q := by
  change Fintype.card (RequestReplication.Copy (completeGraphData m u q hq).toInstance
    (unitCopies m q)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, unitCopies]
  rw [← (requestCode m).sum_comp]
  simp only [Equiv.symm_apply_apply]
  simpa only [UnitRequest, Fintype.card_sigma, Fintype.card_fin]
    using unitRequest_card m q

theorem replicated_edgeOnly (m u q : ℕ) (hq : 0 < q) :
    EdgeOnlyInstance (replicatedGraphData m u q hq) :=
  ⟨fun _ => rfl, (completeGraphData_scope m u q hq).1,
    (completeGraphData_scope m u q hq).2⟩

theorem replicated_vertex_bound (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).Vertex ≤
      12 * unitRequestCount m (m*m) := chosen_vertices_le_copies m hm

theorem replicated_resource_bound (m : ℕ) (hm : 2 ≤ m) :
    (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).resourceCount ≤
      16 * unitRequestCount m (m*m) := by
  change (completeGraphData m (chosenExponent m) (m*m) (by nlinarith)).resourceCount ≤ _
  rw [completeGraphData_resourceCount]
  have hp := chosen_cells_upper m hm
  have hh : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
  have hterm := Nat.mul_le_mul_right (2 ^ chosenExponent m) hh
  have hterm' := Nat.mul_le_mul_right (2 ^ m) (Nat.le_of_lt hp)
  have copies := chosen_original_scale_le_copies m hm
  dsimp [pathSize]
  nlinarith

theorem replicated_fractional_witness (m u q : ℕ) (hq : 0 < q) :
    ∃ f : (replicatedGraphData m u q hq).toInstance.FractionalSolution,
      (replicatedGraphData m u q hq).toInstance.Feasible f ∧
      lpObjective (replicatedGraphData m u q hq).toInstance f =
        lpObjective (graphData m u q hq).toInstance (uniformSolution m u q hq) := by
  obtain ⟨f, feasible, cost⟩ := RequestReplication.canonical_fractional
    (completeGraphData m u q hq).toInstance (unitCopies m q) ((q : ℚ)^m)
    (by positivity) (completeGraphData m u q hq).realization
    (unitCopies_demand m u q hq) (completedSolution m u q hq (uniformSolution m u q hq))
    (completedSolution_feasible m u q hq _ (uniform_feasible m u q hq))
  exact ⟨f, feasible, cost.trans (completedSolution_objective m u q hq _)⟩

theorem replicated_integral_restriction (m u q : ℕ) (hq : 0 < q)
    (routing : (replicatedGraphData m u q hq).toInstance.IntegralRouting) :
    ∃ original : (graphData m u q hq).toInstance.IntegralRouting,
      integralObjective (graphData m u q hq).toInstance original ≤
        integralObjective (replicatedGraphData m u q hq).toInstance routing := by
  obtain ⟨original, cost⟩ := RequestReplication.canonical_restrict
    (completeGraphData m u q hq).toInstance (unitCopies m q) ((q : ℚ)^m)
    (by positivity) (unitCopies_positive m q hq) (completeGraphData m u q hq).realization
    (unitCopies_demand m u q hq) routing
  refine ⟨forgetCompletedRouting m u q hq original, ?_⟩
  rw [← forgetCompletedRouting_objective]
  exact cost

theorem replicated_gap (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).toInstance.FractionalSolution,
      (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).toInstance.Feasible f ∧
      1 ≤ lpObjective (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).toInstance f ∧
      ∀ routing : (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).toInstance.IntegralRouting,
        ((m : ℚ)/4-1/2) *
            lpObjective (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).toInstance f ≤
          integralObjective (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).toInstance routing := by
  have hq : 0 < m*m := by nlinarith
  obtain ⟨f, feasible, same⟩ := replicated_fractional_witness m (chosenExponent m) (m*m) hq
  refine ⟨f, feasible, ?_, ?_⟩
  · rw [same]
    unfold lpObjective
    rw [uniform_buyingCost]
    have nonneg := uniform_rentalCost_nonneg m (chosenExponent m) (m*m) hq
    have power : (1 : ℚ) ≤ 2^m := one_le_pow₀ (by norm_num)
    linarith
  · intro routing
    obtain ⟨original, cost⟩ := replicated_integral_restriction m (chosenExponent m) (m*m) hq routing
    rw [same]
    exact (chosen_gap_comparison m hm original).trans cost

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.replicated_requestCount
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.replicated_gap
