import BuyAtBulkTight.LowerBound.FractionalWitness

/-! Exact buying cost and the rental upper bound of the uniform LP witness. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
open BuyAtBulk

theorem cellPath_lengthSum_le {m u q : ℕ} (hq : 0 < q) (i : Request m) (c : Choice u) :
    (∑ a : Resource m u,
      if resourceEdge a ∈ (cellPath i c).val.edges then length q a else 0) ≤
      2 * connectorLength q i := by
  classical
  have hW := (connectorLength_pos hq i).le
  calc
    _ ≤ ∑ a : Resource m u,
        ((if a = .sourceConnector i c then connectorLength q i else 0) +
         (if a = .rootConnector i c then connectorLength q i else 0)) := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases huse : resourceEdge a ∈ (cellPath i c).val.edges
      · rcases cellPath_resource i c a huse with rfl | rfl | ⟨x, rfl, hx⟩
        · simp [length, huse]
        · simp [length, huse]
        · simp [length]
      · simp only [huse, ite_false]
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp
      ring

theorem pathLength_cellCode (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) (c : Choice u) :
    (graphData m u q hq).toInstance.pathLength (cellCode m u q hq i c) =
      ∑ a : Resource m u,
        if resourceEdge a ∈ (cellPath ((requestCode m).symm i) c).val.edges then length q a else 0 := by
  classical
  rw [Instance.pathLength]
  unfold cellCode
  rw [GraphData.uses_encode]
  simp only [GraphData.pathResources, Finset.sum_filter]
  change (∑ a : Fin (Fintype.card (Resource m u)),
    if resourceEdge ((resourceCode m u).symm a) ∈ (cellPath ((requestCode m).symm i) c).val.edges
      then length q ((resourceCode m u).symm a) else 0) = _
  exact (resourceCode m u).symm.sum_comp (fun a : Resource m u =>
    if resourceEdge a ∈ (cellPath ((requestCode m).symm i) c).val.edges then length q a else 0)

theorem cellCode_length_le (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) (c : Choice u) :
    (graphData m u q hq).toInstance.pathLength (cellCode m u q hq i c) ≤
      2 * connectorLength q ((requestCode m).symm i) := by
  rw [pathLength_cellCode]
  exact cellPath_lengthSum_le hq _ c

theorem uniform_fractionalLength (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) :
    (graphData m u q hq).toInstance.fractionalLength (uniformSolution m u q hq) i =
      ∑ c : Choice u,
        (graphData m u q hq).toInstance.pathLength (cellCode m u q hq i c) * (1 / (2 : ℚ) ^ u) := by
  classical
  let I := (graphData m u q hq).toInstance
  change (∑ p, I.pathLength p *
    (∑ c : Choice u, if cellCode m u q hq i c = p then 1 / (2 : ℚ) ^ u else 0)) = _
  calc
    _ = ∑ p, ∑ c : Choice u,
        if cellCode m u q hq i c = p then I.pathLength p * (1 / (2 : ℚ) ^ u) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [Finset.mul_sum, mul_ite]
    _ = ∑ c : Choice u, ∑ p,
        if cellCode m u q hq i c = p then I.pathLength p * (1 / (2 : ℚ) ^ u) else 0 := Finset.sum_comm
    _ = _ := by simp [I]

theorem uniform_length_le (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) :
    (graphData m u q hq).toInstance.fractionalLength (uniformSolution m u q hq) i ≤
      2 * connectorLength q ((requestCode m).symm i) := by
  rw [uniform_fractionalLength]
  have hp : (0 : ℚ) < 2 ^ u := by positivity
  calc
    _ ≤ ∑ _c : Choice u, (2 * connectorLength q ((requestCode m).symm i)) * (1 / (2 : ℚ) ^ u) := by
      apply Finset.sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_right (cellCode_length_le m u q hq i c) (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum]
      simp [Choice, ne_of_gt hp]

theorem uniform_buyingCost (m u q : ℕ) (hq : 0 < q) :
    (graphData m u q hq).toInstance.buyingCost (uniformSolution m u q hq) = (2 : ℚ) ^ m := by
  change (∑ a : Fin (Fintype.card (Resource m u)),
    buying ((resourceCode m u).symm a) * opening u ((resourceCode m u).symm a)) = _
  rw [(resourceCode m u).symm.sum_comp (fun a => buying a * opening u a), sum_resources]
  have hp : (0 : ℚ) < 2 ^ u := by positivity
  simp only [buying, opening, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [pathSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem uniform_rentalCost_le (m u q : ℕ) (hq : 0 < q) :
    (graphData m u q hq).toInstance.rentalCost (uniformSolution m u q hq) ≤
      (m : ℚ) * (2 : ℚ) ^ m / q := by
  calc
    _ = ∑ i : Fin (Fintype.card (Request m)), demand q ((requestCode m).symm i) *
        (graphData m u q hq).toInstance.fractionalLength (uniformSolution m u q hq) i := rfl
    _ ≤ ∑ i : Fin (Fintype.card (Request m)), demand q ((requestCode m).symm i) *
        (2 * connectorLength q ((requestCode m).symm i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (uniform_length_le m u q hq i) (demand_pos hq _).le
    _ = ∑ i : Request m, demand q i * (2 * connectorLength q i) :=
      (requestCode m).symm.sum_comp (fun i : Request m => demand q i * (2 * connectorLength q i))
    _ = _ := rental_budget hq m

theorem uniform_rentalCost_nonneg (m u q : ℕ) (hq : 0 < q) :
    0 ≤ (graphData m u q hq).toInstance.rentalCost (uniformSolution m u q hq) := by
  let I := (graphData m u q hq).toInstance
  have hpath : ∀ p, 0 ≤ I.pathLength p := by
    intro p
    exact Finset.sum_nonneg fun a ha => I.length_nonneg a
  have hflow := (uniform_feasible m u q hq).2.1
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (I.demand_pos i).le
  exact Finset.sum_nonneg fun p hp => mul_nonneg (hpath p) (hflow i p)

end BuyAtBulkTight.LowerBound.EdgeGap
