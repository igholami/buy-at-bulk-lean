import BuyAtBulkTight.Solver.SparseSubdivisionSubgraph
import BuyAtBulkTight.Solver.SparseSubdivisionFlows

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Sparse-to-full flow transport for arbitrary retained commodity graphs. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseSubdivision.Subgraph
open BuyAtBulk
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance fullFlowDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance fullFlowDecRel (D : GraphData) (H : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel H.Adj := Classical.decRel _
local instance smallFlowDecEq (D : GraphData) (i : Fin D.requestCount) : DecidableEq (Carrier D i) := Classical.decEq _
local instance smallFlowDecRel (D : GraphData) (i : Fin D.requestCount)
    (H : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel (graph D i H).Adj := Classical.decRel _

private theorem univ_equal {A : Type} (a b : Fintype A) :
    @Finset.univ A a = @Finset.univ A b := by rw [Subsingleton.elim a b]

variable (D : GraphData) (i : Fin D.requestCount)
  (H : SimpleGraph (NodeReduction.Vertex D)) (subgraph : H ≤ NodeReduction.graph D)

def liftFlow (f : UnitFlow (SmallPath D i H)) : UnitFlow (FullPath D i H) where
  mass p := f.mass (toSmall D i H subgraph p)
  nonneg p := f.nonneg _
  unit := ((pathEquiv D i H subgraph).sum_comp f.mass).trans f.unit

theorem liftFlow_nodeLoad (f : UnitFlow (SmallPath D i H)) (v : Carrier D i) :
    (liftFlow D i H subgraph f).nodeLoad H v.val = f.nodeLoad (graph D i H) v := by
  rw [UnitFlow.nodeLoad_eq,UnitFlow.nodeLoad_eq]
  calc
    _ = ∑ p : FullPath D i H,
        if v ∈ (toSmall D i H subgraph p).val.support then
          f.mass (toSmall D i H subgraph p) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact if_congr (toSmall_mem D i H subgraph p v).symm rfl rfl
    _ = _ := by
      convert (pathEquiv D i H subgraph).sum_comp
        (fun p => if v ∈ p.val.support then f.mass p else 0) using 1
      all_goals apply Finset.sum_congr (univ_equal _ _)
      all_goals intro p _
      all_goals try dsimp only [pathEquiv,Equiv.coe_fn_mk]
      all_goals split_ifs <;> rfl

theorem liftFlow_nodeLoad_zero (f : UnitFlow (SmallPath D i H))
    (v : NodeReduction.Vertex D) (absent : ¬Retained D i v) :
    (liftFlow D i H subgraph f).nodeLoad H v = 0 := by
  rw [UnitFlow.nodeLoad_eq]
  apply Finset.sum_eq_zero
  intro p _
  have notmem : v ∉ p.val.support := fun member => absent (path_retained D i H subgraph p v member)
  simp only [notmem,ite_false]

theorem liftFlow_grid (f : UnitFlow (SmallPath D i H)) (M : ℕ)
    (grid : ∀ p, OnGrid M (f.mass p)) :
    ∀ p, OnGrid M ((liftFlow D i H subgraph f).mass p) := fun p => grid (toSmall D i H subgraph p)

theorem liftFlow_support_card (f : UnitFlow (SmallPath D i H)) :
    (liftFlow D i H subgraph f).positiveSupport.card = f.positiveSupport.card := by
  have sums := (pathEquiv D i H subgraph).sum_comp (fun p => if f.mass p ≠ 0 then (1 : ℕ) else 0)
  simp only [UnitFlow.positiveSupport,Finset.card_eq_sum_ones,Finset.sum_filter,liftFlow]
  convert sums using 1
  all_goals apply Finset.sum_congr (univ_equal _ _)
  all_goals intro p _
  all_goals try dsimp only [pathEquiv,Equiv.coe_fn_mk]
  all_goals split_ifs <;> rfl

theorem liftFlow_excessCost (f : UnitFlow (SmallPath D i H))
    (buying rental : NodeReduction.Vertex D → ℤ)
    (x : NodeReduction.Vertex D → ℝ) (hx : ∀ v, 0 ≤ x v) :
    graphExcessCost H buying rental x (liftFlow D i H subgraph f) =
      graphExcessCost (graph D i H) (fun v => buying v.val) (fun v => rental v.val)
        (fun v => x v.val) f := by
  unfold graphExcessCost
  rw [full_sum_restrict D i _ (by
    intro v absent
    rw [liftFlow_nodeLoad_zero D i H subgraph f v absent]
    simp [max_eq_right (by linarith [hx v] : -x v ≤ 0)])]
  apply Finset.sum_congr rfl
  intro v _
  rw [liftFlow_nodeLoad]

end BuyAtBulkTight.Solver.Sequential.SparseSubdivision.Subgraph
