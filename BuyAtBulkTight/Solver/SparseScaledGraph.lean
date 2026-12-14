import BuyAtBulkTight.Solver.SparseSubdivisionOracle
import BuyAtBulkTight.Solver.SequentialRestrictedOracleGrid
import BuyAtBulkTight.Solver.SequentialSparsity

/-!
# Rounded costs with the sparse subdivision oracle

This adapter applies the existing cost scaling to the actual sparse network
oracle.  Each commodity's oracle network has n+m+2 vertices.  No flow oracle
or primal-dual identity is supplied by the caller.  Running time is a separate
obligation from this exact mathematical refinement.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseSubdivision
open BuyAtBulk
attribute [local instance] Classical.propDecidable
local instance roundedSparseDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance roundedSparseDecRel (D : GraphData)
    (G : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel G.Adj := Classical.decRel _

variable (D : GraphData)
  (graphs : Fin D.requestCount → SimpleGraph (NodeReduction.Vertex D))
  (subgraphs : ∀ i, graphs i ≤ NodeReduction.graph D)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (ha : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((graphs i).Path (.leaf i false) (.leaf i true))]

def roundedOracle (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ((nodeResourceSystem graphs (fun i => .leaf i false) (fun i => .leaf i true)
      buying rental hb ha).rounded Q L).ExcessOracle M := by
  rw [rounded_node_system]
  exact oracle D graphs subgraphs
    (fun v => integerCoefficient Q L (buying v))
    (fun i v => integerCoefficient Q L (rental i v))
    (fun v => integerCoefficient_nonneg Q L (buying v))
    (fun i v => integerCoefficient_nonneg Q L (rental i v)) M hM

theorem roundedOracle_grid (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.GridValued
      ((nodeResourceSystem graphs (fun i => .leaf i false) (fun i => .leaf i true)
        buying rental hb ha).rounded Q L) M
      (roundedOracle D graphs subgraphs buying rental hb ha Q L M hM) := by
  unfold roundedOracle
  apply ResourceSystem.oracle_grid_mpr
    (rounded_node_system graphs (fun i => .leaf i false) (fun i => .leaf i true)
      buying rental hb ha Q L)
  exact oracle_grid D graphs subgraphs _ _ _ _ M hM

theorem roundedOracle_sparse (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.Sparse
      ((nodeResourceSystem graphs (fun i => .leaf i false) (fun i => .leaf i true)
        buying rental hb ha).rounded Q L) M (4*D.graph.edgeFinset.card+5)
      (roundedOracle D graphs subgraphs buying rental hb ha Q L M hM) := by
  unfold roundedOracle
  apply ResourceSystem.oracle_sparse_mpr
    (rounded_node_system graphs (fun i => .leaf i false) (fun i => .leaf i true)
      buying rental hb ha Q L)
  exact oracle_sparse D graphs subgraphs _ _ _ _ M hM

end BuyAtBulkTight.Solver.Sequential.SparseSubdivision

#print axioms BuyAtBulkTight.Solver.Sequential.SparseSubdivision.roundedOracle_grid
