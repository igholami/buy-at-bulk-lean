import BuyAtBulkTight.Tariff.CompactLayerFlow
import BuyAtBulkTight.Rounding.CompactFlowBridge

/-! Tariff-independent marginal lists on the direct compact clone flow.
The path input contains only the polynomially bounded support extracted
from the compact coordinates. Its traffic bounds use the exact original
layer widths and weighted copy loads. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.CompactLayers
open BuyAtBulk BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)} (f : CompactFlow.Solution G h)
  (private_source : ∀ i, ∃ t, f.source i = Sum.inr t)
  (private_target : ∀ i, ∃ t, f.target i = Sum.inr t)

local instance : DecidableEq (Sigma (Fiber (V := V) (T := T) (h := h))) := Classical.decEq _
local instance : DecidableRel (cloneGraph G (Fiber (h := h))).Adj := Classical.decRel _

def pathLP := ofCompactFlow (solution f private_source private_target)

theorem pathLP_opening (v : V) (j : ThroughputLayers.Copy h) :
    (pathLP f private_source private_target).opening ⟨.inl v,j⟩ = (layers f v).copyWidth j :=
  solution_opening f private_source private_target v j

theorem pathLP_source_private (i : Fin h) :
    (pathLP f private_source private_target).source i ∉ LayerCloning.ordinaryCopies := by
  intro member
  obtain ⟨v, equal⟩ := (Finset.mem_filter.mp member).2
  change f.source i = Sum.inl v at equal
  obtain ⟨t, terminal⟩ := private_source i
  rw [terminal] at equal
  contradiction

theorem pathLP_target_private (i : Fin h) :
    (pathLP f private_source private_target).target i ∉ LayerCloning.ordinaryCopies := by
  intro member
  obtain ⟨v, equal⟩ := (Finset.mem_filter.mp member).2
  change f.target i = Sum.inl v at equal
  obtain ⟨t, terminal⟩ := private_target i
  rw [terminal] at equal
  contradiction

theorem pathLP_fractional_copy_traffic (v : V) (j : ThroughputLayers.Copy h) :
    fractionalTraffic (pathLP f private_source private_target) (fun i => (f.demand i : ℝ))
      ⟨.inl v,j⟩ ≤ (layers f v).copyWidth j * (layers f v).copyLoad j := by
  rw [← solution_copy_load f private_source private_target v j]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left
  · exact ofCompactFlow_load_le (solution f private_source private_target) i ⟨.inl v,j⟩
  · exact Rat.cast_nonneg.mpr (f.demand_pos i).le

theorem pathLP_path_count :
    (∑ i, ((pathLP f private_source private_target).paths i).card) ≤
      h * ((Fintype.card V * (h + 1) + Fintype.card T) ^ 2 + 1) :=
  path_support_bound f private_source private_target

/-- The list is chosen before, and independently of, every tariff query.
This theorem uses the proved marginal-list rounder and the direct compact
clone construction. The separate executable implementation supplies its
machine cost; this statement makes no new execution-time claim. -/
theorem compact_marginal_outputs (hh : 0 < h) :
    ∃ outputs : List (IntegralOutput (pathLP f private_source private_target)),
      outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*
        (2*(Fintype.card V*(h+1)+Fintype.card T))^2 ∧
      (∀ out ∈ outputs, out.SourceSupported) ∧
      ∀ (v : V) (j : ThroughputLayers.Copy h),
        listMean outputs (fun out => buyIndicator out ⟨.inl v,j⟩) ≤
          (69*roundingHeight h)*(layers f v).copyWidth j ∧
        listMean outputs (fun out => traffic out (fun i => (f.demand i : ℝ)) ⟨.inl v,j⟩) ≤
          ((69*roundingHeight h)*(layers f v).copyWidth j)*(layers f v).copyLoad j := by
  obtain ⟨outputs, nonempty, size, supported, marginal⟩ :=
    objective_routing_list (pathLP f private_source private_target) hh
      LayerCloning.ordinaryCopies (pathLP_source_private f private_source private_target)
      (pathLP_target_private f private_source private_target)
      (fun i => (f.demand i : ℝ)) (fun i => Rat.cast_pos.mpr (f.demand_pos i))
  refine ⟨outputs, nonempty, ?_, supported, ?_⟩
  · simpa only [vertex_count] using size
  · intro v j
    have bound := marginal ⟨.inl v,j⟩ (LayerCloning.ordinary_copy_mem v j)
    constructor
    · simpa only [pathLP_opening] using bound.1
    · calc
        _ ≤ (69*roundingHeight h)*
            fractionalTraffic (pathLP f private_source private_target)
              (fun i => (f.demand i : ℝ)) ⟨.inl v,j⟩ := bound.2
        _ ≤ (69*roundingHeight h)*((layers f v).copyWidth j*(layers f v).copyLoad j) :=
          mul_le_mul_of_nonneg_left (pathLP_fractional_copy_traffic f private_source private_target v j)
            (by positivity)
        _ = _ := by ring

end BuyAtBulkTight.Tariff.CompactLayers

#print axioms BuyAtBulkTight.Tariff.CompactLayers.compact_marginal_outputs
