import BuyAtBulkTight.LowerBound.ReplicatedGraph
import BuyAtBulk.EdgeOnlyGap.Items.PositiveLeavesCost

/-! Two distinct private leaves per replicated request produce matching
terminals. The zero-cost leaf extension preserves the fractional witness
and cannot improve any integral routing's cost. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.EdgeGap
open BuyAtBulk BuyAtBulk.EdgeOnlyGap

abbrev matchingReplicatedGraph (m u q : ℕ) (hq : 0 < q) : GraphData :=
  privateLeaves (replicatedGraphData m u q hq) 0 (by norm_num)

theorem matchingReplicated_scope (m u q : ℕ) (hq : 0 < q) :
    MatchingTerminals (matchingReplicatedGraph m u q hq) ∧
      EdgeOnlyInstance (matchingReplicatedGraph m u q hq) := by
  have h := positiveLeavesCost (replicatedGraphData m u q hq)
    (replicated_edgeOnly m u q hq) 0 (by norm_num)
  exact ⟨h.1, h.2.1⟩

theorem matchingReplicated_requestCount (m u q : ℕ) (hq : 0 < q) :
    (matchingReplicatedGraph m u q hq).requestCount = unitRequestCount m q :=
  replicated_requestCount m u q hq

private theorem leaf_vertices (D : GraphData) :
    Fintype.card (privateLeaves D 0 (by norm_num)).Vertex =
      Fintype.card D.Vertex + 2 * D.requestCount := by
  simp only [privateLeaves, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

private theorem leaf_resources (D : GraphData) :
    (privateLeaves D 0 (by norm_num)).resourceCount =
      D.resourceCount + 2 * D.requestCount := by
  simp only [privateLeaves, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

theorem matchingReplicated_vertices (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith)).Vertex ≤
      14 * unitRequestCount m (m*m) := by
  have bound := replicated_vertex_bound m hm
  rw [leaf_vertices, replicated_requestCount]
  omega

theorem matchingReplicated_resources (m : ℕ) (hm : 2 ≤ m) :
    (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith)).resourceCount ≤
      18 * unitRequestCount m (m*m) := by
  have bound := replicated_resource_bound m hm
  rw [leaf_resources, replicated_requestCount]
  omega

theorem matchingReplicated_gap (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith)).toInstance.FractionalSolution,
      (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith)).toInstance.Feasible f ∧
      1 ≤ lpObjective (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith)).toInstance f ∧
      ∀ routing : (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith)).toInstance.IntegralRouting,
        ((m : ℚ)/4-1/2) *
            lpObjective (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith)).toInstance f ≤
          integralObjective (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith)).toInstance routing := by
  have hq : 0 < m*m := by nlinarith
  obtain ⟨f, feasible, lower, gap⟩ := replicated_gap m hm
  have transfer := positiveLeavesCost (replicatedGraphData m (chosenExponent m) (m*m) hq)
    (replicated_edgeOnly m (chosenExponent m) (m*m) hq) 0 (by norm_num)
  obtain ⟨g, gfeasible, same⟩ := transfer.2.2.1 f feasible
  simp only [mul_zero, add_zero] at same
  refine ⟨g, gfeasible, lower.trans_eq same.symm, ?_⟩
  intro routing
  obtain ⟨r, cost⟩ := transfer.2.2.2 routing
  rw [same]
  exact (gap r).trans cost

theorem chosen_unitRequestCount_ge_six (m : ℕ) (hm : 2 ≤ m) :
    6 ≤ unitRequestCount m (m*m) := by
  have bound := (unitRequestCount_bounds m (m*m) (by omega) (by nlinarith)).1
  have power := Nat.pow_le_pow_right (by nlinarith : 0 < 2*(m*m)) (by omega : 1 ≤ m-1)
  simp only [pow_one] at power
  nlinarith

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.matchingReplicated_scope
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.matchingReplicated_gap
