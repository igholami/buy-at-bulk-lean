import BuyAtBulkTight.LowerBound.RootedUniform
import BuyAtBulkTight.LowerBound.LogarithmicEdgeGap

/-! Forgetting directions can only reduce buying cost, and reversing each
rooted simple path preserves its rental cost.  The resulting undirected routes
therefore obey the same dyadic charge. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def rootedPaid {m u : ℕ} (route : ∀ i : Request m, RootPath m u i) :
    Finset (Fin (pathSize m u)) := Finset.univ.filter fun x =>
      resourceDart (.paid x) ∈ rootedBought route ∨
        (resourceDart (.paid x)).symm ∈ rootedBought route

theorem rootedIntegralBuying_expansion {m u : ℕ}
    (route : ∀ i : Request m, RootPath m u i) :
    rootedIntegralBuying route = ∑ x : Fin (pathSize m u),
      ((if resourceDart (.paid x) ∈ rootedBought route then (1 : ℚ) else 0) +
       (if (resourceDart (.paid x)).symm ∈ rootedBought route then (1 : ℚ) else 0)) := by
  calc
    _ = ∑ d : (graph m u).Dart,
        arcCost buying d * (if d ∈ rootedBought route then 1 else 0) := by
      simp only [rootedIntegralBuying, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp
    _ = ∑ a : Resource m u, buying a *
        ((if resourceDart a ∈ rootedBought route then 1 else 0) +
         (if (resourceDart a).symm ∈ rootedBought route then 1 else 0)) := sum_arcCost_mul _ _
    _ = _ := by
      rw [sum_resources]
      simp [buying]

/-- Directed buying pays at least once for every underlying purchased paid
edge.  The two orientations are paid separately when both are used. -/
theorem rootedPaid_card_le_buying {m u : ℕ}
    (route : ∀ i : Request m, RootPath m u i) :
    ((rootedPaid route).card : ℚ) ≤ rootedIntegralBuying route := by
  rw [rootedIntegralBuying_expansion]
  have hc : ((rootedPaid route).card : ℚ) = ∑ x : Fin (pathSize m u),
      if resourceDart (.paid x) ∈ rootedBought route ∨
        (resourceDart (.paid x)).symm ∈ rootedBought route then (1 : ℚ) else 0 := by
    rw [← Finset.sum_filter]
    change ((rootedPaid route).card : ℚ) = ∑ _x ∈ rootedPaid route, (1 : ℚ)
    simp
  rw [hc]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hf : resourceDart (.paid x) ∈ rootedBought route <;>
    by_cases hr : (resourceDart (.paid x)).symm ∈ rootedBought route <;> simp [hf,hr]

def unrootRoute {m u : ℕ} (route : ∀ i : Request m, RootPath m u i)
    (i : Request m) : (graph m u).Path (.source i) .root :=
  ⟨(route i).val.reverse, (route i).property.reverse⟩

theorem unrootRoute_rental {m u : ℕ} (q : ℕ)
    (route : ∀ i : Request m, RootPath m u i) :
    (∑ i : Request m, demand q i * routeLength q (unrootRoute route i).val) =
      rootedIntegralRental q route := by
  unfold rootedIntegralRental
  apply Finset.sum_congr rfl
  intro i hi
  rw [rootedPathLength_eq]
  simp [unrootRoute, routeLength, SimpleGraph.Walk.edges_reverse]

theorem rooted_integral_charge {m u q : ℕ} (hq : 2 ≤ q)
    (route : ∀ i : Request m, RootPath m u i) :
    (2 : ℚ) ^ u * m * (2 : ℚ) ^ m ≤
      (4 * (2 : ℚ) ^ u + m) * rootedIntegralBuying route +
      (2 * (2 : ℚ) ^ u) * rootedIntegralRental q route := by
  let B := (rootedPaid route).image Fin.val
  have hcard : B.card = (rootedPaid route).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hp : ∀ i (x : Fin (pathSize m u)),
      resourceEdge (.paid x) ∈ (unrootRoute route i).val.edges → x.val ∈ B := by
    intro i x hx
    have he : resourceEdge (.paid x) ∈ (route i).val.edges := by
      simpa [unrootRoute, SimpleGraph.Walk.edges_reverse] using hx
    apply Finset.mem_image.mpr
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rcases (resource_mem_edges_iff _ _).mp he with hf | hr
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hf⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hr⟩)
  have hc := graph_integral_charge hq (unrootRoute route) B hp
  rw [hcard, unrootRoute_rental] at hc
  have hbuy := rootedPaid_card_le_buying route
  have hcoef : (0 : ℚ) ≤ 4 * 2 ^ u + m := by positivity
  have hb := mul_le_mul_of_nonneg_left hbuy hcoef
  linarith

theorem rootedIntegralRental_nonneg {m u q : ℕ} (hq : 0 < q)
    (route : ∀ i : Request m, RootPath m u i) : 0 ≤ rootedIntegralRental q route := by
  unfold rootedIntegralRental
  apply Finset.sum_nonneg
  intro i hi
  rw [rootedPathLength_eq]
  exact mul_nonneg (demand_pos hq i).le (routeLength_nonneg q _)

theorem rooted_integral_cost_lower {m u q : ℕ} (hq : 2 ≤ q)
    (route : ∀ i : Request m, RootPath m u i) :
    ((2 : ℚ) ^ u * m * (2 : ℚ) ^ m) / (4 * (2 : ℚ) ^ u + m) ≤
      rootedIntegralBuying route + rootedIntegralRental q route := by
  have hc := rooted_integral_charge hq route
  have hr := rootedIntegralRental_nonneg (by omega : 0 < q) route
  have hp : (0 : ℚ) < 2 ^ u := by positivity
  have hm : (0 : ℚ) ≤ m := by positivity
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 4 * 2 ^ u + m)).mpr
  nlinarith

/-- The finite bidirected gap has exactly the same factor as the undirected
one.  Its LP includes every actual directed simple root-to-source path. -/
theorem rooted_gap_comparison (m u q : ℕ) (hq : 2 ≤ q)
    (route : ∀ i : Request m, RootPath m u i) :
    gapFactor m u q *
      (rootedBuying (rootedUniform m u) + rootedRental q (rootedUniform m u)) ≤
      rootedIntegralBuying route + rootedIntegralRental q route := by
  have hqp : 0 < q := by omega
  have hfrac : rootedBuying (rootedUniform m u) + rootedRental q (rootedUniform m u) ≤
      (2 : ℚ) ^ m + (m : ℚ) * (2 : ℚ) ^ m / q := by
    rw [rootedUniform_buying, rootedUniform_rental_eq m u q hqp]
    linarith [uniform_rentalCost_le m u q hqp]
  calc
    _ ≤ gapFactor m u q * ((2 : ℚ) ^ m + (m : ℚ) * (2 : ℚ) ^ m / q) :=
      mul_le_mul_of_nonneg_left hfrac (gapFactor_nonneg m u q)
    _ = ((2 : ℚ) ^ u * m * (2 : ℚ) ^ m) / (4 * (2 : ℚ) ^ u + m) := by
      have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hqp
      have hp : (0 : ℚ) < 2 ^ u := by positivity
      have hc : 4 * (2 : ℚ) ^ u + m ≠ 0 := by positivity
      have hd : (q : ℚ) + m ≠ 0 := by positivity
      unfold gapFactor
      field_simp
    _ ≤ _ := rooted_integral_cost_lower hq route

theorem rooted_uniform_cost_pos (m u q : ℕ) (hq : 0 < q) :
    0 < rootedBuying (rootedUniform m u) + rootedRental q (rootedUniform m u) := by
  rw [rootedUniform_objective_eq m u q hq]
  exact uniform_cost_pos m u q hq

theorem rooted_chosen_gap (m : ℕ) (hm : 2 ≤ m)
    (route : ∀ i : Request m, RootPath m (chosenExponent m) i) :
    ((m : ℚ) / 4 - 1/2) *
      (rootedBuying (rootedUniform m (chosenExponent m)) +
       rootedRental (m*m) (rootedUniform m (chosenExponent m))) ≤
      rootedIntegralBuying route + rootedIntegralRental (m*m) route := by
  have hc := rooted_gap_comparison m (chosenExponent m) (m*m) (chosen_q_ge_two m hm) route
  have hp := rooted_uniform_cost_pos m (chosenExponent m) (m*m) (by nlinarith)
  have hfactor := chosen_gapFactor_lower m hm
  exact (mul_le_mul_of_nonneg_right hfactor hp.le).trans hc

theorem rooted_gap (m : ℕ) (hm : 2 ≤ m) :
    RootedFeasible (rootedUniform m (chosenExponent m)) ∧
    0 < rootedBuying (rootedUniform m (chosenExponent m)) +
      rootedRental (m*m) (rootedUniform m (chosenExponent m)) ∧
    ∀ route : ∀ i : Request m, RootPath m (chosenExponent m) i,
      ((m : ℚ) / 4 - 1/2) *
        (rootedBuying (rootedUniform m (chosenExponent m)) +
         rootedRental (m*m) (rootedUniform m (chosenExponent m))) ≤
        rootedIntegralBuying route + rootedIntegralRental (m*m) route :=
  ⟨rootedUniform_feasible _ _, rooted_uniform_cost_pos _ _ _ (by nlinarith),
    fun route => rooted_chosen_gap m hm route⟩

theorem rooted_integral_nonempty (m u : ℕ) :
    Nonempty (∀ i : Request m, RootPath m u i) :=
  ⟨fun i => rootedCellPath i ⟨0, by positivity⟩⟩

#print axioms rooted_gap
#print axioms rootedUniform_objective_eq

end
end BuyAtBulkTight.LowerBound.EdgeGap
