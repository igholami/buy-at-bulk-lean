import BuyAtBulkTight.Solver.SparseSubdivisionSubgraphFlows
import BuyAtBulkTight.Solver.SequentialRoutingGrid

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The actual one-request oracle runs on n+m+2 vertices and returns to the
full resource system through the proved path equivalence. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseSubdivision
open BuyAtBulk
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance oracleFullDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance oracleFullDecRel (D : GraphData) (H : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel H.Adj := Classical.decRel _
local instance oracleSmallDecEq (D : GraphData) (i : Fin D.requestCount) : DecidableEq (Carrier D i) := Classical.decEq _
local instance oracleSmallDecRel (D : GraphData) (i : Fin D.requestCount)
    (H : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel (Subgraph.graph D i H).Adj := Classical.decRel _

structure Data (D : GraphData) (i : Fin D.requestCount)
    (H : SimpleGraph (NodeReduction.Vertex D)) [Nonempty (Subgraph.FullPath D i H)]
    (buying rental : NodeReduction.Vertex D → ℤ) (x : NodeReduction.Vertex D → ℝ) (M : ℕ) where
  flow : UnitFlow (Subgraph.FullPath D i H)
  price : NodeReduction.Vertex D → ℝ
  flow_grid : ∀ p, OnGrid M (flow.mass p)
  flow_sparse : flow.positiveSupport.card ≤ 4*D.graph.edgeFinset.card+5
  price_integral : ∀ v, ∃ z : ℤ, price v = z
  price_nonneg : ∀ v, 0 ≤ price v
  price_le : ∀ v, price v ≤ (buying v : ℝ)
  primal_dual : graphExcessCost H buying rental x flow =
    graphDistance H (.leaf i false) (.leaf i true) (fun v => (rental v : ℝ)+price v) -
      ∑ v, price v*x v

def data (D : GraphData) (i : Fin D.requestCount)
    (H : SimpleGraph (NodeReduction.Vertex D)) (subgraph : H ≤ NodeReduction.graph D)
    [Nonempty (Subgraph.FullPath D i H)] {M : ℕ} (hM : 0 < M)
    (x : NodeReduction.Vertex D → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : NodeReduction.Vertex D → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) : Data D i H buying rental x M := by
  letI : Nonempty (Subgraph.SmallPath D i H) := Subgraph.smallPath_nonempty D i H subgraph
  let small := executingGraphExcessData (Subgraph.graph D i H) (source D i) (target D i) hM
    (fun v => x v.val) (fun v => hx v.val) (fun v => grid v.val)
    (fun v => buying v.val) (fun v => rental v.val) (fun v => hb v.val) (fun v => ha v.val)
  refine {
    flow := Subgraph.liftFlow D i H subgraph small.flow
    price := extend D i small.price
    flow_grid := Subgraph.liftFlow_grid D i H subgraph small.flow M small.flow_grid
    flow_sparse := ?_
    price_integral := ?_
    price_nonneg := ?_
    price_le := ?_
    primal_dual := ?_ }
  · rw [Subgraph.liftFlow_support_card]
    have bound := Subgraph.dart_card_le D i H subgraph
    exact small.flow_sparse.trans (by omega)
  · intro v
    by_cases hv : Retained D i v
    · simpa [extend,hv] using small.price_integral ⟨v,hv⟩
    · exact ⟨0,by simp [extend,hv]⟩
  · intro v
    by_cases hv : Retained D i v
    · simpa [extend,hv] using small.price_nonneg ⟨v,hv⟩
    · simp [extend,hv]
  · intro v
    by_cases hv : Retained D i v
    · simpa [extend,hv] using small.price_le ⟨v,hv⟩
    · simpa [extend,hv] using (show (0 : ℝ) ≤ (buying v : ℝ) by exact_mod_cast hb v)
  · rw [Subgraph.liftFlow_excessCost D i H subgraph small.flow buying rental x hx]
    have distances := Subgraph.distance_eq D i H subgraph
      (fun v => (rental v : ℝ)+extend D i small.price v)
    simp only [extend_retained] at distances
    rw [← distances,extend_pairing]
    exact small.primal_dual

variable (D : GraphData)
  (graphs : Fin D.requestCount → SimpleGraph (NodeReduction.Vertex D))
  (subgraphs : ∀ i, graphs i ≤ NodeReduction.graph D)
  (buying : NodeReduction.Vertex D → ℤ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℤ)
  (hb : ∀ v, 0 ≤ buying v) (ha : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty (Subgraph.FullPath D i (graphs i))]

def oracle (M : ℕ) (hM : 0 < M) :
    (graphResourceSystem graphs (fun i => .leaf i false) (fun i => .leaf i true)
      buying rental hb ha).ExcessOracle M where
  solve i x grid bounds :=
    let output := data D i (graphs i) (subgraphs i) hM x (fun v => (bounds v).1) grid
      buying (rental i) hb (ha i)
    responseFromGraphIdentity graphs (fun i => .leaf i false) (fun i => .leaf i true)
      buying rental hb ha i x output.flow output.price output.price_nonneg output.price_le output.primal_dual

theorem oracle_grid (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.GridValued
      (graphResourceSystem graphs (fun i => .leaf i false) (fun i => .leaf i true) buying rental hb ha) M
      (oracle D graphs subgraphs buying rental hb ha M hM) := by
  intro i x grid bounds p
  exact (data D i (graphs i) (subgraphs i) hM x (fun v => (bounds v).1) grid
    buying (rental i) hb (ha i)).flow_grid p

theorem oracle_sparse (M : ℕ) (hM : 0 < M) (i : Fin D.requestCount)
    (x : NodeReduction.Vertex D → ℝ) (grid : ∀ v, OnGrid M (x v))
    (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) :
    ((oracle D graphs subgraphs buying rental hb ha M hM).solve i x grid bounds).flow.positiveSupport.card ≤
      4*D.graph.edgeFinset.card+5 := by
  exact (data D i (graphs i) (subgraphs i) hM x (fun v => (bounds v).1) grid
    buying (rental i) hb (ha i)).flow_sparse

end BuyAtBulkTight.Solver.Sequential.SparseSubdivision

#print axioms BuyAtBulkTight.Solver.Sequential.SparseSubdivision.oracle
#print axioms BuyAtBulkTight.Solver.Sequential.SparseSubdivision.oracle_grid
#print axioms BuyAtBulkTight.Solver.Sequential.SparseSubdivision.oracle_sparse
