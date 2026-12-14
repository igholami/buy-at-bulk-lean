import BuyAtBulkTight.LowerBound.CellPaths
import BuyAtBulkTight.LowerBound.EdgeSums

/-! The explicit uniform fractional routing in the complete graph-path LP. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
open BuyAtBulk

/-- Paid path edges have opening `1/p`; connectors have opening one. -/
def opening {m : ℕ} (u : ℕ) : Resource m u → ℚ
  | .paid _ => 1 / (2 : ℚ) ^ u
  | _ => 1

noncomputable def cellCode (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) (c : Choice u) :
    Fin (graphData m u q hq).toInstance.pathCount :=
  (graphData m u q hq).encode i (cellPath ((requestCode m).symm i) c)

noncomputable def uniformSolution (m u q : ℕ) (hq : 0 < q) :
    (graphData m u q hq).toInstance.FractionalSolution where
  opening a := opening u ((resourceCode m u).symm a)
  flow i p := ∑ c : Choice u,
    if cellCode m u q hq i c = p then 1 / (2 : ℚ) ^ u else 0

@[simp] theorem allowed_cellCode (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) (c : Choice u) :
    (graphData m u q hq).toInstance.allowed i (cellCode m u q hq i c) = true :=
  (graphData m u q hq).allowed_encode i _

@[simp] theorem uses_cellCode (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) (c : Choice u)
    (a : Fin (Fintype.card (Resource m u))) :
    a ∈ (graphData m u q hq).toInstance.uses (cellCode m u q hq i c) ↔
      resourceEdge ((resourceCode m u).symm a) ∈ (cellPath ((requestCode m).symm i) c).val.edges := by
  unfold cellCode
  rw [GraphData.uses_encode]
  simp [GraphData.pathResources, graphData]

theorem uniform_resourceFlow (m u q : ℕ) (hq : 0 < q)
    (i : Fin (Fintype.card (Request m))) (a : Fin (Fintype.card (Resource m u))) :
    (graphData m u q hq).toInstance.resourceFlow (uniformSolution m u q hq) i a =
      ∑ c : Choice u,
        if resourceEdge ((resourceCode m u).symm a) ∈ (cellPath ((requestCode m).symm i) c).val.edges
          then 1 / (2 : ℚ) ^ u else 0 := by
  classical
  let D := graphData m u q hq
  change (∑ p, if a ∈ D.toInstance.uses p then
    ∑ c : Choice u, if cellCode m u q hq i c = p then 1 / (2 : ℚ) ^ u else 0 else 0) = _
  calc
    _ = ∑ p, ∑ c : Choice u, if cellCode m u q hq i c = p then
        (if a ∈ D.toInstance.uses p then 1 / (2 : ℚ) ^ u else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases ha : a ∈ D.toInstance.uses p <;> simp [ha]
    _ = ∑ c : Choice u, ∑ p, if cellCode m u q hq i c = p then
        (if a ∈ D.toInstance.uses p then 1 / (2 : ℚ) ^ u else 0) else 0 := Finset.sum_comm
    _ = ∑ c : Choice u, if a ∈ D.toInstance.uses (cellCode m u q hq i c)
        then 1 / (2 : ℚ) ^ u else 0 := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      change (if a ∈ (graphData m u q hq).toInstance.uses (cellCode m u q hq i c)
        then 1 / (2 : ℚ) ^ u else 0) = _
      have hi := uses_cellCode m u q hq i c a
      by_cases he : resourceEdge ((resourceCode m u).symm a) ∈ (cellPath ((requestCode m).symm i) c).val.edges
      · have hu := hi.mpr he
        simp only [hu, he, ite_true]
      · have hu : a ∉ (graphData m u q hq).toInstance.uses (cellCode m u q hq i c) := fun h => he (hi.mp h)
        simp only [hu, he, ite_false]

theorem paid_choice_sum_le {m u : ℕ} (i : Request m) (x : Fin (pathSize m u)) :
    (∑ c : Choice u, if resourceEdge (.paid x) ∈ (cellPath i c).val.edges
      then 1 / (2 : ℚ) ^ u else 0) ≤ 1 / (2 : ℚ) ^ u := by
  classical
  let C := Finset.univ.filter fun c : Choice u => resourceEdge (.paid x) ∈ (cellPath i c).val.edges
  have hcard : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd
    exact left_half_unique i c d
      (cellPath_paid i c x (Finset.mem_filter.mp hc).2)
      (cellPath_paid i d x (Finset.mem_filter.mp hd).2)
  have hcardQ : (C.card : ℚ) ≤ 1 := by exact_mod_cast hcard
  calc
    _ = (C.card : ℚ) * (1 / (2 : ℚ) ^ u) := by
      rw [← Finset.sum_filter]
      change (∑ _c ∈ C, 1 / (2 : ℚ) ^ u) = _
      simp
    _ ≤ 1 * (1 / (2 : ℚ) ^ u) := mul_le_mul_of_nonneg_right hcardQ (by positivity)
    _ = _ := one_mul _

theorem choice_sum_le_one {m u : ℕ} (i : Request m) (a : Resource m u) :
    (∑ c : Choice u, if resourceEdge a ∈ (cellPath i c).val.edges
      then 1 / (2 : ℚ) ^ u else 0) ≤ 1 := by
  have hpos : (0 : ℚ) < 2 ^ u := by positivity
  calc
    _ ≤ ∑ _c : Choice u, 1 / (2 : ℚ) ^ u := by
      apply Finset.sum_le_sum
      intro c hc
      split_ifs
      · exact le_rfl
      · positivity
    _ = 1 := by simp [Choice, ne_of_gt hpos]

/-- Feasibility is in the original all-simple-path LP, rather than a
restricted collection of the displayed cell routes. -/
theorem uniform_feasible (m u q : ℕ) (hq : 0 < q) :
    (graphData m u q hq).toInstance.Feasible (uniformSolution m u q hq) := by
  classical
  have hp : (0 : ℚ) < 2 ^ u := by positivity
  have hp1 : (1 : ℚ) ≤ 2 ^ u := by
    have hpn : 1 ≤ (2 : ℕ) ^ u := Nat.succ_le_of_lt (by positivity)
    exact_mod_cast hpn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    change 0 ≤ opening u ((resourceCode m u).symm a) ∧ opening u ((resourceCode m u).symm a) ≤ 1
    cases (resourceCode m u).symm a <;> simp only [opening]
    · exact ⟨by positivity, (div_le_one hp).mpr hp1⟩
    · norm_num
    · norm_num
  · intro i p
    change 0 ≤ ∑ c : Choice u, if cellCode m u q hq i c = p then 1 / (2 : ℚ) ^ u else 0
    positivity
  · intro i p hpfalse
    change (∑ c : Choice u, if cellCode m u q hq i c = p then 1 / (2 : ℚ) ^ u else 0) = 0
    apply Finset.sum_eq_zero
    intro c hc
    have hne : cellCode m u q hq i c ≠ p := by
      intro h
      have ha := allowed_cellCode m u q hq i c
      rw [h, hpfalse] at ha
      contradiction
    simp [hne]
  · intro i
    change (∑ p, ∑ c : Choice u, if cellCode m u q hq i c = p then 1 / (2 : ℚ) ^ u else 0) = 1
    rw [Finset.sum_comm]
    simp [Choice, ne_of_gt hp]
  · intro i a
    rw [uniform_resourceFlow]
    change _ ≤ opening u ((resourceCode m u).symm a)
    cases h : (resourceCode m u).symm a with
    | paid x => exact paid_choice_sum_le ((requestCode m).symm i) x
    | sourceConnector k d => exact choice_sum_le_one ((requestCode m).symm i) (.sourceConnector k d)
    | rootConnector k d => exact choice_sum_le_one ((requestCode m).symm i) (.rootConnector k d)

end BuyAtBulkTight.LowerBound.EdgeGap
