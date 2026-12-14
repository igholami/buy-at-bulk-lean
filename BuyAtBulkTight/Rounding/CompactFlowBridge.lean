import BuyAtBulkTight.Rounding.NodeLPBridge
import BuyAtBulk.Model.CompactFlowReverse

/-! A finite path-list interface for compact rational flow decomposition.
Only the proved positive support is stored. The representation and its size
bound are mathematical; no machine running-time bound is asserted here. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulk BuyAtBulkTight.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} {h : ℕ}
  (f : CompactFlow.Solution G h)

local instance : DecidableEq V := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

theorem compact_support_sum (i : Fin h)
    (value : G.Path (f.source i) (f.target i) → ℝ) :
    (∑ p ∈ CompactFlow.pathSupport (f.pathFlow i), (f.pathFlow i p : ℝ) * value p) =
      ∑ p, (f.pathFlow i p : ℝ) * value p := by
  rw [CompactFlow.pathSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases nonzero : f.pathFlow i p ≠ 0
  · exact if_pos nonzero
  · have zero : f.pathFlow i p = 0 := not_ne_iff.mp nonzero
    rw [if_neg nonzero]
    simp [zero]

/-- The sparse support obtained by the proved compact-flow decomposition. -/
def ofCompactFlow :
    FinitePathLP G (Fin h) (fun i => G.Path (f.source i) (f.target i)) :=
  { ofNodeLP f.toNodeLP with
    paths := fun i => CompactFlow.pathSupport (f.pathFlow i)
    unit := fun i => by
      change (∑ p ∈ CompactFlow.pathSupport (f.pathFlow i), (f.pathFlow i p : ℝ)) = 1
      simpa only [mul_one] using
        (compact_support_sum f i (fun _ => 1)).trans (by
          simp only [mul_one]
          exact_mod_cast f.pathFlow_unit i)
    capacity := fun i v =>
      (resourceLoad_mono (Finset.filter_subset _ _) (fun p => (f.pathFlow i p : ℝ))
        (fun p => p.val.support.toFinset) (fun p => Rat.cast_nonneg.mpr (f.pathFlow_nonneg i p)) v).trans
          ((ofNodeLP f.toNodeLP).capacity i v) }

theorem ofCompactFlow_load_le (i : Fin h) (v : V) :
    resourceLoad ((ofCompactFlow f).paths i) ((ofCompactFlow f).flow i)
      (fun p => ((ofCompactFlow f).path i p).val.support.toFinset) v ≤ (f.node i v : ℝ) := by
  have exactSum :
      resourceLoad ((ofCompactFlow f).paths i) ((ofCompactFlow f).flow i)
        (fun p => ((ofCompactFlow f).path i p).val.support.toFinset) v =
      ((∑ p, if v ∈ p.val.support then f.pathFlow i p else 0 : ℚ) : ℝ) := by
    have sum := compact_support_sum f i (fun p => if v ∈ p.val.support then 1 else 0)
    simpa only [ofCompactFlow, ofNodeLP, CompactFlow.Solution.toNodeLP,
      resourceLoad, List.mem_toFinset, mul_ite, mul_one, mul_zero, Rat.cast_sum,
      apply_ite, Rat.cast_zero] using sum
  rw [exactSum]
  exact Rat.cast_le.mpr (f.pathFlow_nodes_le i v)

theorem ofCompactFlow_path_count :
    (∑ i, ((ofCompactFlow f).paths i).card) ≤ h * (Fintype.card V ^ 2 + 1) :=
  f.total_pathFlow_support_bound

theorem ofCompactFlow_all_positive (i : Fin h) (p : G.Path (f.source i) (f.target i))
    (member : p ∈ (ofCompactFlow f).paths i) : 0 < (ofCompactFlow f).flow i p := by
  have nonzero : f.pathFlow i p ≠ 0 := (Finset.mem_filter.mp member).2
  exact Rat.cast_pos.mpr (lt_of_le_of_ne (f.pathFlow_nonneg i p) (Ne.symm nonzero))

end BuyAtBulkTight.Rounding

#print axioms BuyAtBulkTight.Rounding.ofCompactFlow
#print axioms BuyAtBulkTight.Rounding.ofCompactFlow_load_le
