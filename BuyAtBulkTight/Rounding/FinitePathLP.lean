import BuyAtBulkTight.Rounding.FiniteQuantile
import BuyAtBulkTight.Rounding.NodeWalks

/-!
# Explicit finite path-flow input

The input consists of actual simple paths in the original graph.  Path
indices may depend on the request.  All opening constraints are imposed
separately for each request.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Packing
open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
theorem pathCost_eq_sum (weight : V → ℝ) {s t : V} (path : G.Path s t) :
    walkCost weight path.val = ∑ v ∈ path.val.support.toFinset, weight v := by
  symm
  exact List.sum_toFinset _ path.property.support_nodup

/-- A finite explicit form of the node-resource path LP.  No routing or
rounding conclusion is part of the input. -/
structure FinitePathLP (G : SimpleGraph V) (I : Type*) (P : I → Type*) where
  source : I → V
  target : I → V
  paths : (i : I) → Finset (P i)
  path : (i : I) → P i → G.Path (source i) (target i)
  flow : (i : I) → P i → ℝ
  buying : V → ℝ
  length : V → ℝ
  opening : V → ℝ
  buying_nonneg : ∀ v, 0 ≤ buying v
  length_nonneg : ∀ v, 0 ≤ length v
  opening_nonneg : ∀ v, 0 ≤ opening v
  opening_le_one : ∀ v, opening v ≤ 1
  flow_nonneg : ∀ i p, 0 ≤ flow i p
  unit : ∀ i, ∑ p ∈ paths i, flow i p = 1
  capacity : ∀ i v, resourceLoad (paths i) (flow i)
    (fun p => (path i p).val.support.toFinset) v ≤ opening v
  source_buying : ∀ i, buying (source i) = 0
  source_length : ∀ i, length (source i) = 0
  target_buying : ∀ i, buying (target i) = 0
  target_length : ∀ i, length (target i) = 0

namespace FinitePathLP

variable {P : I → Type*} (lp : FinitePathLP G I P)

def buyingBudget : ℝ := ∑ v, lp.buying v * lp.opening v

def pathBuying (i : I) (p : P i) : ℝ := walkCost lp.buying (lp.path i p).val

def pathLength (i : I) (p : P i) : ℝ := walkCost lp.length (lp.path i p).val

def fractionalLength (i : I) : ℝ := ∑ p ∈ lp.paths i, lp.flow i p * lp.pathLength i p

theorem buyingBudget_nonneg : 0 ≤ lp.buyingBudget :=
  Finset.sum_nonneg (fun v _ => mul_nonneg (lp.buying_nonneg v) (lp.opening_nonneg v))

omit [Fintype V] in
theorem pathBuying_nonneg (i : I) (p : P i) : 0 ≤ lp.pathBuying i p :=
  walkCost_nonneg lp.buying lp.buying_nonneg (lp.path i p).val

omit [Fintype V] in
theorem pathLength_nonneg (i : I) (p : P i) : 0 ≤ lp.pathLength i p :=
  walkCost_nonneg lp.length lp.length_nonneg (lp.path i p).val

omit [Fintype V] in
theorem fractionalLength_nonneg (i : I) : 0 ≤ lp.fractionalLength i :=
  Finset.sum_nonneg (fun p _ => mul_nonneg (lp.flow_nonneg i p) (lp.pathLength_nonneg i p))

theorem weighted_pathCost_eq_load (weight : V → ℝ) (i : I) :
    (∑ p ∈ lp.paths i, lp.flow i p * walkCost weight (lp.path i p).val) =
      ∑ v, weight v * resourceLoad (lp.paths i) (lp.flow i)
        (fun p => (lp.path i p).val.support.toFinset) v := by
  have h := weighted_incidence_identity (lp.paths i) (Finset.univ : Finset V)
    (lp.flow i) (fun p => (lp.path i p).val.support.toFinset) weight
  convert h using 1
  apply Finset.sum_congr rfl
  intro p _
  rw [pathCost_eq_sum]
  congr 2
  ext v
  simp

/-- The buying mean of a single request is charged to the common opening
budget by its own opening constraints. -/
theorem buyingMean_le_budget (i : I) :
    (∑ p ∈ lp.paths i, lp.flow i p * lp.pathBuying i p) ≤ lp.buyingBudget := by
  change (∑ p ∈ lp.paths i, lp.flow i p * walkCost lp.buying (lp.path i p).val) ≤ _
  rw [lp.weighted_pathCost_eq_load]
  exact Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (lp.capacity i v) (lp.buying_nonneg v))

def retained (cutoff : ℝ) (i : I) : Finset (P i) :=
  retainedPaths (lp.paths i) (lp.flow i) (lp.pathLength i) cutoff

omit [Fintype V] in
theorem retained_load_le (cutoff : ℝ) (i : I) (v : V) :
    resourceLoad (lp.retained cutoff i) (lp.flow i)
      (fun p => (lp.path i p).val.support.toFinset) v ≤ lp.opening v := by
  exact (resourceLoad_mono (Finset.filter_subset _ _) (lp.flow i)
    (fun p => (lp.path i p).val.support.toFinset) (lp.flow_nonneg i) v).trans (lp.capacity i v)

/-- The retained distribution and cheapest path are produced directly
from the LP input, with both budgets and commodity capacities preserved. -/
theorem exists_retained (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (i : I) :
    ∃ cutoff q, IsFiniteQuantile (lp.paths i) (lp.flow i) (lp.pathLength i) ρ cutoff ∧
      q ∈ lp.retained cutoff i ∧
      (∀ p ∈ lp.retained cutoff i, lp.pathBuying i q ≤ lp.pathBuying i p) ∧
      lp.pathBuying i q ≤ lp.buyingBudget / ρ ∧
      cutoff ≤ lp.fractionalLength i / (1 - ρ) ∧
      ρ ≤ ∑ p ∈ lp.retained cutoff i, lp.flow i p := by
  exact exists_retained_quantile (lp.paths i) (lp.flow i) (lp.pathLength i)
    (lp.pathBuying i) ρ lp.buyingBudget (lp.flow_nonneg i) (lp.pathLength_nonneg i)
    (lp.pathBuying_nonneg i) hρ hρ1 (lp.unit i) (lp.buyingMean_le_budget i)

theorem exists_retained_closed (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (i : I) :
    ∃ cutoff q, IsFiniteQuantile (lp.paths i) (lp.flow i) (lp.pathLength i) ρ cutoff ∧
      q ∈ lp.retained cutoff i ∧
      (∀ p ∈ lp.retained cutoff i, lp.pathBuying i q ≤ lp.pathBuying i p) ∧
      lp.pathBuying i q ≤ lp.buyingBudget / ρ ∧
      ρ ≤ ∑ p ∈ lp.retained cutoff i, lp.flow i p := by
  exact exists_retained_quantile_closed (lp.paths i) (lp.flow i) (lp.pathLength i)
    (lp.pathBuying i) ρ lp.buyingBudget (lp.flow_nonneg i)
    (lp.pathBuying_nonneg i) hρ hρ1 (lp.unit i) (lp.buyingMean_le_budget i)

end FinitePathLP
end BuyAtBulkTight.Rounding
