import BuyAtBulkTight.Solver.SparsePreprocessed
import BuyAtBulkTight.Solver.SparseRestrictedOracle

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparsePreprocessed
open BuyAtBulk
local instance sparsePreprocessedGridDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sparsePreprocessedGridDecRel (D : GraphData)
    (G : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel G.Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable
variable (D : GraphData)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((NodeReduction.graph D).Path (.leaf i false) (.leaf i true))]

theorem solve_onGrid (K : ℕ) (hh : 0 < D.requestCount) (hK : 4 ≤ K) (L : ℝ)
    (paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
      ((D.requestCount : ℝ)*L) i)) :
    ResourceSystem.FractionalRouting.OnGrid (original D buying rental hb hc)
      (denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K)
      (solve D buying rental hb hc K hh hK L paths) := by
  letI := paths
  unfold solve
  apply ResourceSystem.fromRestricted_onGrid
  apply ResourceSystem.fromRounded_onGrid
  apply ResourceSystem.solve_onGrid
  exact SparseRestricted.roundedOracle_grid D buying rental hb hc
    ((D.requestCount : ℝ)*L) _ L _ _

theorem run_onGrid_of_minimum (K : ℕ) (hh : 0 < D.requestCount) (hK : 4 ≤ K) (L : ℝ)
    (fallback f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting,
      f.cost ≤ g.cost) (upper : f.cost ≤ (D.requestCount : ℝ)*L) :
    ResourceSystem.FractionalRouting.OnGrid (original D buying rental hb hc)
      (denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K)
      (run D buying rental hb hc K hh hK L fallback) := by
  have paths := ((original D buying rental hb hc).optimum_restriction
    ((D.requestCount : ℝ)*L) f minimum upper).1
  rw [run,dite_eq_left paths]
  exact solve_onGrid D buying rental hb hc K hh hK L paths

theorem solve_sparse (K : ℕ) (hh : 0 < D.requestCount) (hK : 4 ≤ K) (L : ℝ)
    (paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
      ((D.requestCount : ℝ)*L) i)) (i : Fin D.requestCount) :
    ((solve D buying rental hb hc K hh hK L paths).flow i).positiveSupport.card ≤
      4*D.graph.edgeFinset.card+5 := by
  letI := paths
  unfold solve
  rw [ResourceSystem.fromRestricted_support_card]
  apply ResourceSystem.solve_sparse
  exact SparseRestricted.roundedOracle_sparse D buying rental hb hc
    ((D.requestCount : ℝ)*L) _ L _ _

theorem run_sparse_of_minimum (K : ℕ) (hh : 0 < D.requestCount) (hK : 4 ≤ K) (L : ℝ)
    (fallback f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting,
      f.cost ≤ g.cost) (upper : f.cost ≤ (D.requestCount : ℝ)*L) (i : Fin D.requestCount) :
    ((run D buying rental hb hc K hh hK L fallback).flow i).positiveSupport.card ≤
      4*D.graph.edgeFinset.card+5 := by
  have paths := ((original D buying rental hb hc).optimum_restriction
    ((D.requestCount : ℝ)*L) f minimum upper).1
  rw [run,dite_eq_left paths]
  exact solve_sparse D buying rental hb hc K hh hK L paths i

end BuyAtBulkTight.Solver.Sequential.SparsePreprocessed

#print axioms BuyAtBulkTight.Solver.Sequential.SparsePreprocessed.run_onGrid_of_minimum
