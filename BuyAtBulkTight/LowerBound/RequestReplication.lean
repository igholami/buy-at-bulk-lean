import BuyAtBulk.Model.RealizationTransport
import BuyAtBulk.EdgeOnlyGap.Items.LPObjective
import BuyAtBulk.EdgeOnlyGap.Items.IntegralObjective
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact replication into unit-demand requests

The paper divides every rental length by a common positive scale `S` and
replaces request `i` by `c i = S * demand i` copies. Copying its fractional
flow preserves the objective exactly. Conversely, choosing a cheapest copy
for each old request cannot increase buying or rental cost. Graph realization
is retained, including completeness for all simple paths.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.RequestReplication
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

variable (I : Instance) (c : Fin I.requestCount → ℕ)

abbrev Copy := (i : Fin I.requestCount) × Fin (c i)

def code : Copy I c ≃ Fin (Fintype.card (Copy I c)) := Fintype.equivFin _

def parent (j : Fin (Fintype.card (Copy I c))) : Fin I.requestCount :=
  ((code I c).symm j).1

@[simp] theorem parent_code (i : Fin I.requestCount) (k : Fin (c i)) :
    parent I c (code I c ⟨i, k⟩) = i := by simp [parent]

theorem sum_copies (f : Fin (Fintype.card (Copy I c)) → ℚ) :
    (∑ j, f j) = ∑ i, ∑ k : Fin (c i), f (code I c ⟨i, k⟩) := by
  rw [← (code I c).sum_comp f, Fintype.sum_sigma]

theorem sum_parent (f : Fin I.requestCount → ℚ) :
    (∑ j, f (parent I c j)) = ∑ i, (c i : ℚ) * f i := by
  rw [sum_copies]
  simp only [parent_code, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

variable (S : ℚ) (hS : 0 < S)

abbrev data : Instance where
  resourceCount := I.resourceCount
  requestCount := Fintype.card (Copy I c)
  pathCount := I.pathCount
  allowed := fun j p => I.allowed (parent I c j) p
  uses := I.uses
  buying := I.buying
  length := fun a => I.length a / S
  demand := fun _ => 1
  buying_nonneg := I.buying_nonneg
  length_nonneg := fun a => div_nonneg (I.length_nonneg a) hS.le
  demand_pos := fun _ => by norm_num

def fractional (f : I.FractionalSolution) : (data I c S hS).FractionalSolution where
  opening := f.opening
  flow := fun j p => f.flow (parent I c j) p

theorem fractional_feasible (f : I.FractionalSolution) (hf : I.Feasible f) :
    (data I c S hS).Feasible (fractional I c S hS f) := by
  refine ⟨hf.1, ?_, ?_, ?_, ?_⟩
  · exact fun j p => hf.2.1 (parent I c j) p
  · exact fun j p => hf.2.2.1 (parent I c j) p
  · exact fun j => hf.2.2.2.1 (parent I c j)
  · exact fun j a => hf.2.2.2.2 (parent I c j) a

theorem pathLength (p : Fin I.pathCount) :
    (data I c S hS).pathLength p = I.pathLength p / S := by
  simp only [Instance.pathLength, data, div_eq_mul_inv, Finset.sum_mul]

theorem fractionalLength (f : I.FractionalSolution)
    (j : Fin (Fintype.card (Copy I c))) :
    (data I c S hS).fractionalLength (fractional I c S hS f) j =
      I.fractionalLength f (parent I c j) / S := by
  unfold Instance.fractionalLength
  simp only [pathLength, fractional, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

@[simp] theorem fractional_buyingCost (f : I.FractionalSolution) :
    (data I c S hS).buyingCost (fractional I c S hS f) = I.buyingCost f := rfl

theorem fractional_rentalCost
    (counts : ∀ i, (c i : ℚ) = S * I.demand i) (f : I.FractionalSolution) :
    (data I c S hS).rentalCost (fractional I c S hS f) = I.rentalCost f := by
  unfold Instance.rentalCost
  simp only [fractionalLength, data, one_mul]
  rw [sum_parent I c (fun i => I.fractionalLength f i / S)]
  apply Finset.sum_congr rfl
  intro i _
  rw [counts]
  field_simp [ne_of_gt hS] <;> ring

theorem fractional_objective
    (counts : ∀ i, (c i : ℚ) = S * I.demand i) (f : I.FractionalSolution) :
    lpObjective (data I c S hS) (fractional I c S hS f) = lpObjective I f := by
  unfold lpObjective
  rw [fractional_buyingCost, fractional_rentalCost I c S hS counts]

variable (hc : ∀ i, 0 < c i)

include hc in
theorem exists_cheapest_copy (r : (data I c S hS).IntegralRouting)
    (i : Fin I.requestCount) :
    ∃ k : Fin (c i), ∀ l : Fin (c i),
      I.pathLength (r.path (code I c ⟨i, k⟩)) ≤
        I.pathLength (r.path (code I c ⟨i, l⟩)) := by
  obtain ⟨k, _, minimal⟩ := (Finset.univ : Finset (Fin (c i))).exists_min_image
    (fun k => I.pathLength (r.path (code I c ⟨i, k⟩)))
    ⟨⟨0, hc i⟩, Finset.mem_univ _⟩
  exact ⟨k, fun l => minimal l (Finset.mem_univ l)⟩

def cheapestCopy (r : (data I c S hS).IntegralRouting) (i : Fin I.requestCount) :
    Fin (c i) := Classical.choose (exists_cheapest_copy I c S hS hc r i)

theorem cheapestCopy_le (r : (data I c S hS).IntegralRouting)
    (i : Fin I.requestCount) (k : Fin (c i)) :
    I.pathLength (r.path (code I c ⟨i, cheapestCopy I c S hS hc r i⟩)) ≤
      I.pathLength (r.path (code I c ⟨i, k⟩)) :=
  Classical.choose_spec (exists_cheapest_copy I c S hS hc r i) k

def restrict (r : (data I c S hS).IntegralRouting) : I.IntegralRouting where
  path := fun i => r.path (code I c ⟨i, cheapestCopy I c S hS hc r i⟩)
  allowed_path := fun i => by
    have legal := r.allowed_path (code I c ⟨i, cheapestCopy I c S hS hc r i⟩)
    simpa only [data, parent_code] using legal

theorem restrict_usedResources (r : (data I c S hS).IntegralRouting) :
    I.usedResources (restrict I c S hS hc r) ⊆ (data I c S hS).usedResources r := by
  classical
  intro a belongs
  rcases Finset.mem_biUnion.mp belongs with ⟨i, _, used⟩
  exact Finset.mem_biUnion.mpr
    ⟨code I c ⟨i, cheapestCopy I c S hS hc r i⟩, Finset.mem_univ _, used⟩

theorem restrict_buyingCost (r : (data I c S hS).IntegralRouting) :
    I.integralBuyingCost (restrict I c S hS hc r) ≤
      (data I c S hS).integralBuyingCost r := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (restrict_usedResources I c S hS hc r)
  exact fun a _ _ => I.buying_nonneg a

theorem restrict_rentalCost
    (counts : ∀ i, (c i : ℚ) = S * I.demand i)
    (r : (data I c S hS).IntegralRouting) :
    I.integralRentalCost (restrict I c S hS hc r) ≤
      (data I c S hS).integralRentalCost r := by
  unfold Instance.integralRentalCost
  change (∑ i, I.demand i * I.pathLength ((restrict I c S hS hc r).path i)) ≤
    ∑ j, 1 * (data I c S hS).pathLength (r.path j)
  simp only [one_mul, pathLength]
  rw [sum_copies]
  apply Finset.sum_le_sum
  intro i _
  calc
    I.demand i * I.pathLength ((restrict I c S hS hc r).path i) =
        ∑ _k : Fin (c i),
          I.pathLength (r.path (code I c ⟨i, cheapestCopy I c S hS hc r i⟩)) / S := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, counts, restrict]
      field_simp [ne_of_gt hS] <;> ring
    _ ≤ _ := Finset.sum_le_sum fun k _ =>
      div_le_div_of_nonneg_right (cheapestCopy_le I c S hS hc r i k) hS.le

theorem restrict_objective
    (counts : ∀ i, (c i : ℚ) = S * I.demand i)
    (r : (data I c S hS).IntegralRouting) :
    integralObjective I (restrict I c S hS hc r) ≤
      integralObjective (data I c S hS) r :=
  add_le_add (restrict_buyingCost I c S hS hc r)
    (restrict_rentalCost I c S hS hc counts r)

/-- The very same graph, with the indexed copies as its commodity list.
Both soundness and completeness are inherited from the original graph. -/
def realization (R : I.GraphRealization) : (data I c S hS).GraphRealization where
  Vertex := R.Vertex
  vertexFintype := R.vertexFintype
  graph := R.graph
  source := fun j => R.source (parent I c j)
  target := fun j => R.target (parent I c j)
  location := R.location
  location_injective := R.location_injective
  location_valid := R.location_valid
  path_sound := fun j p => R.path_sound (parent I c j) p
  path_complete := fun j => R.path_complete (parent I c j)

abbrev graphData (R : I.GraphRealization) : GraphData :=
  RealizationTransport.graphData (data I c S hS) (realization I c S hS R)

theorem canonical_fractional
    (R : I.GraphRealization) (counts : ∀ i, (c i : ℚ) = S * I.demand i)
    (f : I.FractionalSolution) (hf : I.Feasible f) :
    ∃ g : (graphData I c S hS R).toInstance.FractionalSolution,
      (graphData I c S hS R).toInstance.Feasible g ∧
      lpObjective (graphData I c S hS R).toInstance g = lpObjective I f := by
  let f' := fractional I c S hS f
  have hf' := fractional_feasible I c S hS f hf
  refine ⟨RealizationTransport.canonicalSolution _ _ f' hf',
    RealizationTransport.canonical_feasible _ _ f' hf', ?_⟩
  change _ + _ = _
  rw [RealizationTransport.canonical_buyingCost, RealizationTransport.canonical_rentalCost]
  exact fractional_objective I c S hS counts f

include hc in
theorem canonical_restrict
    (R : I.GraphRealization) (counts : ∀ i, (c i : ℚ) = S * I.demand i)
    (r : (graphData I c S hS R).toInstance.IntegralRouting) :
    ∃ original : I.IntegralRouting,
      integralObjective I original ≤
        integralObjective (graphData I c S hS R).toInstance r := by
  obtain ⟨r', _, buying, rental⟩ := RealizationTransport.project_routing _ _ r
  refine ⟨restrict I c S hS hc r', ?_⟩
  calc
    _ ≤ integralObjective (data I c S hS) r' := restrict_objective I c S hS hc counts r'
    _ = _ := by unfold integralObjective; rw [buying, rental]

end BuyAtBulkTight.LowerBound.RequestReplication

#print axioms BuyAtBulkTight.LowerBound.RequestReplication.canonical_fractional
#print axioms BuyAtBulkTight.LowerBound.RequestReplication.canonical_restrict
