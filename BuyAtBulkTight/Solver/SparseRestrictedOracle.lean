import BuyAtBulkTight.Solver.SparseScaledGraph

/-! Integrating the sparse oracle with the actual expensive-resource deletions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseRestricted
open BuyAtBulk
attribute [local instance] Classical.propDecidable
local instance sparseRestrictedDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sparseRestrictedDecRel (D : GraphData)
    (G : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel G.Adj := Classical.decRel _

variable (D : GraphData)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v) (B : ℝ)

abbrev original := nodeResourceSystem (fun _ => NodeReduction.graph D)
  (fun i => .leaf i false) (fun i => .leaf i true) buying rental hb hc

variable [∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath B i)]

theorem retained_subgraph (i : Fin D.requestCount) :
    RestrictedNodeSystem.retainedGraphs (fun _ => NodeReduction.graph D)
      buying rental B i ≤ NodeReduction.graph D := by
  intro u v adjacency
  exact adjacency.1

def roundedOracle (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    (((original D buying rental hb hc).restrictedSystem B).rounded Q L).ExcessOracle M := by
  let graphs := fun _ : Fin D.requestCount => NodeReduction.graph D
  let source : Fin D.requestCount → NodeReduction.Vertex D := fun i => .leaf i false
  let target : Fin D.requestCount → NodeReduction.Vertex D := fun i => .leaf i true
  letI : ∀ i, Nonempty
      ((RestrictedNodeSystem.retainedGraphs graphs buying rental B i).Path (source i) (target i)) :=
    RestrictedNodeSystem.retained_path_nonempty graphs source target buying rental hb hc B
  rw [RestrictedNodeSystem.rounded_restricted_eq_reindex]
  apply ResourceSystem.reindexOracle
  exact SparseSubdivision.roundedOracle D
    (RestrictedNodeSystem.retainedGraphs graphs buying rental B)
    (retained_subgraph D buying rental B)
    ((original D buying rental hb hc).restrictedSystem B).buying
    ((original D buying rental hb hc).restrictedSystem B).rental
    ((original D buying rental hb hc).restrictedSystem B).buying_nonneg
    ((original D buying rental hb hc).restrictedSystem B).rental_nonneg Q L M hM

theorem roundedOracle_grid (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.GridValued
      (((original D buying rental hb hc).restrictedSystem B).rounded Q L) M
      (roundedOracle D buying rental hb hc B Q L M hM) := by
  let graphs := fun _ : Fin D.requestCount => NodeReduction.graph D
  let source : Fin D.requestCount → NodeReduction.Vertex D := fun i => .leaf i false
  let target : Fin D.requestCount → NodeReduction.Vertex D := fun i => .leaf i true
  letI : ∀ i, Nonempty
      ((RestrictedNodeSystem.retainedGraphs graphs buying rental B i).Path (source i) (target i)) :=
    RestrictedNodeSystem.retained_path_nonempty graphs source target buying rental hb hc B
  unfold roundedOracle
  apply ResourceSystem.oracle_grid_mpr
    (RestrictedNodeSystem.rounded_restricted_eq_reindex graphs source target buying rental hb hc B Q L)
  apply ResourceSystem.reindexOracle_grid
  exact SparseSubdivision.roundedOracle_grid D
    (RestrictedNodeSystem.retainedGraphs graphs buying rental B)
    (retained_subgraph D buying rental B)
    ((original D buying rental hb hc).restrictedSystem B).buying
    ((original D buying rental hb hc).restrictedSystem B).rental
    ((original D buying rental hb hc).restrictedSystem B).buying_nonneg
    ((original D buying rental hb hc).restrictedSystem B).rental_nonneg Q L M hM

theorem roundedOracle_sparse (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.Sparse
      (((original D buying rental hb hc).restrictedSystem B).rounded Q L) M
      (4*D.graph.edgeFinset.card+5) (roundedOracle D buying rental hb hc B Q L M hM) := by
  let graphs := fun _ : Fin D.requestCount => NodeReduction.graph D
  let source : Fin D.requestCount → NodeReduction.Vertex D := fun i => .leaf i false
  let target : Fin D.requestCount → NodeReduction.Vertex D := fun i => .leaf i true
  letI : ∀ i, Nonempty
      ((RestrictedNodeSystem.retainedGraphs graphs buying rental B i).Path (source i) (target i)) :=
    RestrictedNodeSystem.retained_path_nonempty graphs source target buying rental hb hc B
  unfold roundedOracle
  apply ResourceSystem.oracle_sparse_mpr
    (RestrictedNodeSystem.rounded_restricted_eq_reindex graphs source target buying rental hb hc B Q L)
  apply ResourceSystem.reindexOracle_sparse
  exact SparseSubdivision.roundedOracle_sparse D
    (RestrictedNodeSystem.retainedGraphs graphs buying rental B)
    (retained_subgraph D buying rental B)
    ((original D buying rental hb hc).restrictedSystem B).buying
    ((original D buying rental hb hc).restrictedSystem B).rental
    ((original D buying rental hb hc).restrictedSystem B).buying_nonneg
    ((original D buying rental hb hc).restrictedSystem B).rental_nonneg Q L M hM

end BuyAtBulkTight.Solver.Sequential.SparseRestricted

#print axioms BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle
#print axioms BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_grid
