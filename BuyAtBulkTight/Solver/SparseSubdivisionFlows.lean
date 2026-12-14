import BuyAtBulkTight.Solver.SparseSubdivisionPaths

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Exact transport of a sparse-carrier distribution back to the full graph.
Only the retained vertices have nonzero throughput. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseSubdivision
open BuyAtBulk
open scoped BigOperators
local instance sparseFlowFullDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sparseFlowFullDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
local instance sparseFlowSmallDecEq (D : GraphData) (i : Fin D.requestCount) : DecidableEq (Carrier D i) := Classical.decEq _
local instance sparseFlowSmallDecRel (D : GraphData) (i : Fin D.requestCount) : DecidableRel (graph D i).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable

private theorem univ_equal {A : Type} (a b : Fintype A) :
    @Finset.univ A a = @Finset.univ A b := by rw [Subsingleton.elim a b]

def liftFlow (D : GraphData) (i : Fin D.requestCount) (f : UnitFlow (SmallPath D i)) :
    UnitFlow (FullPath D i) where
  mass p := f.mass (toSmall D i p)
  nonneg p := f.nonneg _
  unit := ((pathEquiv D i).sum_comp f.mass).trans f.unit

theorem liftFlow_nodeLoad (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (SmallPath D i)) (v : Carrier D i) :
    (liftFlow D i f).nodeLoad (NodeReduction.graph D) v.val = f.nodeLoad (graph D i) v := by
  rw [UnitFlow.nodeLoad_eq,UnitFlow.nodeLoad_eq]
  calc
    _ = ∑ p : FullPath D i,
        if v ∈ (toSmall D i p).val.support then f.mass (toSmall D i p) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact if_congr (toSmall_mem D i p v).symm rfl rfl
    _ = _ := by
      convert (pathEquiv D i).sum_comp
        (fun p => if v ∈ p.val.support then f.mass p else 0) using 1
      all_goals apply Finset.sum_congr (univ_equal _ _)
      all_goals intro p _
      all_goals try dsimp only [pathEquiv,Equiv.coe_fn_mk]
      all_goals split_ifs <;> rfl

theorem liftFlow_nodeLoad_zero (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (SmallPath D i)) (v : NodeReduction.Vertex D) (absent : ¬Retained D i v) :
    (liftFlow D i f).nodeLoad (NodeReduction.graph D) v = 0 := by
  rw [UnitFlow.nodeLoad_eq]
  apply Finset.sum_eq_zero
  intro p _
  have notmem : v ∉ p.val.support := fun member => absent (path_retained D i p v member)
  simp only [notmem,ite_false]

theorem liftFlow_grid (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (SmallPath D i)) (M : ℕ) (grid : ∀ p, OnGrid M (f.mass p)) :
    ∀ p, OnGrid M ((liftFlow D i f).mass p) := fun p => grid (toSmall D i p)

theorem liftFlow_support_card (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (SmallPath D i)) :
    (liftFlow D i f).positiveSupport.card = f.positiveSupport.card := by
  have sums := (pathEquiv D i).sum_comp (fun p => if f.mass p ≠ 0 then (1 : ℕ) else 0)
  simp only [UnitFlow.positiveSupport,Finset.card_eq_sum_ones,Finset.sum_filter,liftFlow]
  convert sums using 1
  all_goals apply Finset.sum_congr (univ_equal _ _)
  all_goals intro p _
  all_goals try dsimp only [pathEquiv,Equiv.coe_fn_mk]
  all_goals split_ifs <;> rfl

def extend (D : GraphData) (i : Fin D.requestCount) (value : Carrier D i → ℝ)
    (v : NodeReduction.Vertex D) : ℝ :=
  if h : Retained D i v then value ⟨v,h⟩ else 0

@[simp] theorem extend_retained (D : GraphData) (i : Fin D.requestCount)
    (value : Carrier D i → ℝ) (v : Carrier D i) : extend D i value v.val = value v := by
  simp [extend,v.property]

theorem extend_sum (D : GraphData) (i : Fin D.requestCount) (value : Carrier D i → ℝ) :
    ∑ v, extend D i value v = ∑ v, value v := by
  exact Finset.sum_congr_set {v | Retained D i v} (extend D i value) value
    (by intro v hv; change Retained D i v at hv; simp [extend,hv])
    (by intro v hv; change ¬Retained D i v at hv; simp [extend,hv])

theorem full_sum_restrict (D : GraphData) (i : Fin D.requestCount)
    (value : NodeReduction.Vertex D → ℝ)
    (zero : ∀ v, ¬Retained D i v → value v=0) :
    ∑ v, value v = ∑ v : Carrier D i, value v.val := by
  calc
    _ = ∑ v, extend D i (fun w => value w.val) v := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : Retained D i v
      · simp [extend,hv]
      · simp [extend,hv,zero v hv]
    _ = _ := extend_sum D i _

theorem liftFlow_excessCost (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (SmallPath D i)) (buying rental : NodeReduction.Vertex D → ℤ)
    (x : NodeReduction.Vertex D → ℝ) (hx : ∀ v, 0 ≤ x v) :
    graphExcessCost (NodeReduction.graph D) buying rental x (liftFlow D i f) =
      graphExcessCost (graph D i) (fun v => buying v.val) (fun v => rental v.val)
        (fun v => x v.val) f := by
  unfold graphExcessCost
  rw [full_sum_restrict D i _ (by
    intro v absent
    rw [liftFlow_nodeLoad_zero D i f v absent]
    simp [max_eq_right (by linarith [hx v] : -x v ≤ 0)])]
  apply Finset.sum_congr rfl
  intro v _
  rw [liftFlow_nodeLoad]

theorem extend_pairing (D : GraphData) (i : Fin D.requestCount)
    (price : Carrier D i → ℝ) (x : NodeReduction.Vertex D → ℝ) :
    ∑ v, extend D i price v*x v = ∑ v : Carrier D i, price v*x v.val := by
  rw [full_sum_restrict D i _ (by intro v absent; simp [extend,absent])]
  simp only [extend_retained]

end BuyAtBulkTight.Solver.Sequential.SparseSubdivision
