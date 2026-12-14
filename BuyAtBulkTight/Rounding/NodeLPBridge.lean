import BuyAtBulkTight.Rounding.FinitePathLP
import BuyAtBulk.UpperBound.NodeLP
import Mathlib.Data.Rat.BigOperators

/-!
# Rational node-path LP to the explicit real input

The path objects and graph are unchanged.  Only scalar coefficients are
cast from `ℚ` to `ℝ`; the buying and rental benchmarks are preserved.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Packing BuyAtBulk.UpperBound
open scoped BigOperators

variable {V : Type} [Fintype V] {G : SimpleGraph V} {h : ℕ}

local instance : DecidableEq V := Classical.decEq V

def ofNodeLP (lp : NodeLP G h) :
    FinitePathLP G (Fin h) (fun i => G.Path (lp.source i) (lp.target i)) := by
  classical
  refine {
    source := lp.source
    target := lp.target
    paths := fun _ => Finset.univ
    path := fun _ p => p
    flow := fun i p => (lp.flow i p : ℝ)
    buying := fun v => (lp.buying v : ℝ)
    length := fun v => (lp.physical v : ℝ)
    opening := fun v => (lp.opening v : ℝ)
    buying_nonneg := ?_
    length_nonneg := ?_
    opening_nonneg := ?_
    opening_le_one := ?_
    flow_nonneg := ?_
    unit := ?_
    capacity := ?_
    source_buying := ?_
    source_length := ?_
    target_buying := ?_
    target_length := ?_ }
  · intro v; exact_mod_cast lp.buying_nonneg v
  · intro v; exact_mod_cast lp.physical_nonneg v
  · intro v; exact_mod_cast (lp.opening_bounds v).1
  · intro v; exact_mod_cast (lp.opening_bounds v).2
  · intro i p; exact_mod_cast lp.flow_nonneg i p
  · intro i; exact_mod_cast lp.unit i
  · intro i v
    simp only [resourceLoad, List.mem_toFinset]
    have hcast : ((∑ p, if v ∈ p.val.support then lp.flow i p else 0 : ℚ) : ℝ) ≤
        (lp.opening v : ℝ) := by exact_mod_cast lp.capacity i v
    simpa only [Rat.cast_sum, apply_ite, Rat.cast_zero] using hcast
  · intro i; exact_mod_cast lp.source_buying i
  · intro i; exact_mod_cast lp.source_physical i
  · intro i; exact_mod_cast lp.target_buying i
  · intro i; exact_mod_cast lp.target_physical i

@[simp] theorem ofNodeLP_path (lp : NodeLP G h) (i : Fin h)
    (p : G.Path (lp.source i) (lp.target i)) : (ofNodeLP lp).path i p = p := rfl

@[simp] theorem ofNodeLP_buyingBudget (lp : NodeLP G h) :
    (ofNodeLP lp).buyingBudget = (lp.buyingBudget : ℝ) := by
  classical
  simp only [FinitePathLP.buyingBudget, NodeLP.buyingBudget, ofNodeLP, Rat.cast_sum, Rat.cast_mul]

omit [Fintype V] in
theorem cast_pathWeight (weight : V → ℚ) {s t : V} (p : G.Path s t) :
    walkCost (fun v => (weight v : ℝ)) p.val = (BuyAtBulk.NodeMetric.walkWeight G weight p.val : ℝ) := by
  classical
  rw [pathCost_eq_sum]
  simp [BuyAtBulk.NodeMetric.walkWeight, Rat.cast_sum]

@[simp] theorem ofNodeLP_fractionalLength (lp : NodeLP G h) (i : Fin h) :
    (ofNodeLP lp).fractionalLength i = (lp.fractionalLength i : ℝ) := by
  classical
  simp only [FinitePathLP.fractionalLength, FinitePathLP.pathLength, ofNodeLP,
    NodeLP.fractionalLength, Rat.cast_sum, Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [cast_pathWeight]
  ring

end BuyAtBulkTight.Rounding
