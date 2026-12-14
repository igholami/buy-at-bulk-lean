import BuyAtBulkTight.LowerBound.RootedModel
import BuyAtBulkTight.LowerBound.FractionalCosts

/-! The dyadic fractional witness remains feasible with exactly the same
cost after reversing its cell paths in the bidirected rooted relaxation. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

@[simp] theorem resourceDart_inj {m u : ℕ} (a b : Resource m u) :
    resourceDart a = resourceDart b ↔ a = b := by
  constructor
  · intro h
    apply resourceEdge_injective
    simpa using congrArg SimpleGraph.Dart.edge h
  · exact congrArg resourceDart

@[simp] theorem resourceDart_symm_inj {m u : ℕ} (a b : Resource m u) :
    (resourceDart a).symm = (resourceDart b).symm ↔ a = b := by
  constructor
  · intro h
    exact (resourceDart_inj a b).mp (by simpa using congrArg SimpleGraph.Dart.symm h)
  · intro h
    subst b
    rfl

@[simp] theorem resourceDart_ne_symm {m u : ℕ} (a b : Resource m u) :
    resourceDart a ≠ (resourceDart b).symm := by
  intro h
  have he : resourceEdge a = resourceEdge b := by
    simpa using congrArg SimpleGraph.Dart.edge h
  have hab := resourceEdge_injective he
  subst b
  exact (SimpleGraph.Dart.symm_ne (resourceDart a)) h.symm

@[simp] theorem resourceDart_symm_ne {m u : ℕ} (a b : Resource m u) :
    (resourceDart a).symm ≠ resourceDart b := Ne.symm (resourceDart_ne_symm b a)

def rootedOpening {m : ℕ} (u : ℕ) (d : (graph m u).Dart) : ℚ :=
  if ∃ x : Fin (pathSize m u), d = resourceDart (.paid x) then 1 / (2 : ℚ) ^ u
  else if ∃ x : Fin (pathSize m u), d = (resourceDart (.paid x)).symm then 0
  else 1

def reverseOpening {m u : ℕ} : Resource m u → ℚ
  | .paid _ => 0
  | _ => 1

@[simp] theorem rootedOpening_forward {m u : ℕ} (a : Resource m u) :
    rootedOpening u (resourceDart a) = opening u a := by
  cases a <;> simp [rootedOpening, opening]

@[simp] theorem rootedOpening_reverse {m u : ℕ} (a : Resource m u) :
    rootedOpening u (resourceDart a).symm = reverseOpening a := by
  cases a <;> simp [rootedOpening, reverseOpening]

def rootedUniform (m u : ℕ) : RootedSolution m u where
  opening := rootedOpening u
  flow i p := ∑ c : Choice u, if rootedCellPath i c = p then 1 / (2 : ℚ) ^ u else 0

theorem rootedUniform_arcFlow {m u : ℕ} (i : Request m) (d : (graph m u).Dart) :
    rootedArcFlow (rootedUniform m u) i d =
      ∑ c : Choice u, if d ∈ (rootedCellPath i c).val.darts then 1 / (2 : ℚ) ^ u else 0 := by
  unfold rootedArcFlow
  change (∑ p, if d ∈ p.val.darts then
    ∑ c : Choice u, if rootedCellPath i c = p then 1 / (2 : ℚ) ^ u else 0 else 0) = _
  calc
    _ = ∑ p : RootPath m u i, ∑ c : Choice u,
        if rootedCellPath i c = p then
          (if d ∈ p.val.darts then 1 / (2 : ℚ) ^ u else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hd : d ∈ p.val.darts <;> simp [hd]
    _ = ∑ c : Choice u, ∑ p : RootPath m u i,
        if rootedCellPath i c = p then
          (if d ∈ p.val.darts then 1 / (2 : ℚ) ^ u else 0) else 0 := Finset.sum_comm
    _ = _ := by simp

theorem rootedUniform_feasible (m u : ℕ) : RootedFeasible (rootedUniform m u) := by
  have hp : (0 : ℚ) < 2 ^ u := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro d
    change 0 ≤ rootedOpening u d
    unfold rootedOpening
    split_ifs <;> positivity
  · intro i p
    dsimp [rootedUniform]
    positivity
  · intro i
    change (∑ p : RootPath m u i, ∑ c : Choice u,
      if rootedCellPath i c = p then 1 / (2 : ℚ) ^ u else 0) = 1
    rw [Finset.sum_comm]
    simp [Choice, ne_of_gt hp]
  · intro i d
    rw [rootedUniform_arcFlow]
    change _ ≤ rootedOpening u d
    by_cases hf : ∃ x : Fin (pathSize m u), d = resourceDart (.paid x)
    · obtain ⟨x,rfl⟩ := hf
      rw [rootedOpening_forward]
      change _ ≤ 1 / (2 : ℚ) ^ u
      calc
        _ ≤ ∑ c : Choice u, if resourceEdge (.paid x) ∈ (cellPath i c).val.edges
            then 1 / (2 : ℚ) ^ u else 0 := by
          apply Finset.sum_le_sum
          intro c hc
          by_cases ha : resourceDart (.paid x) ∈ (rootedCellPath i c).val.darts
          · have he : resourceEdge (.paid x) ∈ (rootedCellPath i c).val.edges :=
              (resource_mem_edges_iff _ _).mpr (Or.inl ha)
            have he' : resourceEdge (.paid x) ∈ (cellPath i c).val.edges := by
              simpa [rootedCellPath, SimpleGraph.Walk.edges_reverse] using he
            simp [ha, he']
          · simp only [ha, ite_false]
            split_ifs <;> positivity
        _ ≤ _ := paid_choice_sum_le i x
    · by_cases hr : ∃ x : Fin (pathSize m u), d = (resourceDart (.paid x)).symm
      · obtain ⟨x,rfl⟩ := hr
        simp [rootedOpening_reverse, reverseOpening, rootedCellPath_no_reverse_paid]
      · rw [rootedOpening, if_neg hf, if_neg hr]
        calc
          _ ≤ ∑ _c : Choice u, 1 / (2 : ℚ) ^ u := by
            apply Finset.sum_le_sum
            intro c hc
            split_ifs <;> simp <;> positivity
          _ = 1 := by simp [Choice, ne_of_gt hp]

theorem rootedUniform_buying (m u : ℕ) :
    rootedBuying (rootedUniform m u) = (2 : ℚ) ^ m := by
  unfold rootedBuying
  rw [sum_arcCost_mul, sum_resources]
  have hp : (0 : ℚ) < 2 ^ u := by positivity
  simp only [rootedUniform, rootedOpening_forward, rootedOpening_reverse,
    opening, reverseOpening, buying, zero_add, add_zero, one_mul, zero_mul,
    Finset.sum_const_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [pathSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem rootedCellPath_length {m u : ℕ} (q : ℕ) (i : Request m) (c : Choice u) :
    rootedPathLength q (rootedCellPath i c) = routeLength q (cellPath i c).val := by
  rw [rootedPathLength_eq]
  simp [routeLength, rootedCellPath, SimpleGraph.Walk.edges_reverse]

theorem rootedUniform_fractionalLength {m u : ℕ} (q : ℕ) (i : Request m) :
    (∑ p : RootPath m u i, rootedPathLength q p * (rootedUniform m u).flow i p) =
      ∑ c : Choice u, routeLength q (cellPath i c).val * (1 / (2 : ℚ) ^ u) := by
  change (∑ p, rootedPathLength q p *
    ∑ c : Choice u, if rootedCellPath i c = p then 1 / (2 : ℚ) ^ u else 0) = _
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [rootedCellPath_length]

theorem rootedUniform_rental_eq (m u q : ℕ) (hq : 0 < q) :
    rootedRental q (rootedUniform m u) =
      (graphData m u q hq).toInstance.rentalCost (uniformSolution m u q hq) := by
  let I := (graphData m u q hq).toInstance
  calc
    _ = ∑ i : Request m, demand q i *
        ∑ c : Choice u, routeLength q (cellPath i c).val * (1 / (2 : ℚ) ^ u) := by
      unfold rootedRental
      simp_rw [rootedUniform_fractionalLength]
    _ = ∑ i : Fin (Fintype.card (Request m)),
        demand q ((requestCode m).symm i) *
          ∑ c : Choice u, routeLength q (cellPath ((requestCode m).symm i) c).val *
            (1 / (2 : ℚ) ^ u) :=
      ((requestCode m).symm.sum_comp (fun i : Request m => demand q i *
        ∑ c : Choice u, routeLength q (cellPath i c).val * (1 / (2 : ℚ) ^ u))).symm
    _ = _ := by
      unfold BuyAtBulk.Instance.rentalCost
      apply Finset.sum_congr rfl
      intro i hi
      rw [uniform_fractionalLength]
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      rw [pathLength_cellCode]
      rfl

theorem rootedUniform_objective_eq (m u q : ℕ) (hq : 0 < q) :
    rootedBuying (rootedUniform m u) + rootedRental q (rootedUniform m u) =
      (graphData m u q hq).toInstance.buyingCost (uniformSolution m u q hq) +
      (graphData m u q hq).toInstance.rentalCost (uniformSolution m u q hq) := by
  rw [rootedUniform_buying, uniform_buyingCost, rootedUniform_rental_eq m u q hq]

end
end BuyAtBulkTight.LowerBound.EdgeGap
