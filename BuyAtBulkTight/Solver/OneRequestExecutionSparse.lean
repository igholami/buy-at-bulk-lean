import BuyAtBulkTight.Solver.SparseSubdivisionOracle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The exact compact result behind the sparse oracle response

The active sparse oracle is refined by the two-result compact computation.
Its returned path distribution is the designated semantic decoder, its
resource loads are the raw first result's throughputs, and its final prices
are exactly the second result's traversal prices with integer saturation and
zero extension.  The correctness theorem has no supplied optimum or flow
solver premise.  Efficient implementation of the two integral selections and
the surrounding sparse state remains a separate refinement obligation.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.SparseSubdivision

open BuyAtBulk
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance executionFullDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance executionFullDecRel (D : GraphData)
    (H : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel H.Adj := Classical.decRel _
local instance executionSmallDecEq (D : GraphData) (i : Fin D.requestCount) :
    DecidableEq (Carrier D i) := Classical.decEq _
local instance executionSmallDecRel (D : GraphData) (i : Fin D.requestCount)
    (H : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel (Subgraph.graph D i H).Adj :=
  Classical.decRel _

/-- The exact two-result computation used inside the bounded sparse view. -/
def compactExecution (D : GraphData) (i : Fin D.requestCount)
    (H : SimpleGraph (NodeReduction.Vertex D)) (subgraph : H ≤ NodeReduction.graph D)
    [Nonempty (Subgraph.FullPath D i H)] {M : ℕ} (hM : 0 < M)
    (x : NodeReduction.Vertex D → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : NodeReduction.Vertex D → ℤ) := by
  letI : Nonempty (Subgraph.SmallPath D i H) := Subgraph.smallPath_nonempty D i H subgraph
  exact graphExecution (Subgraph.graph D i H) (source D i) (target D i) hM
    (fun v => x v.val) (fun v => hx v.val) (fun v => grid v.val)
    (fun v => buying v.val) (fun v => rental v.val)

theorem data_flow_eq_execution (D : GraphData) (i : Fin D.requestCount)
    (H : SimpleGraph (NodeReduction.Vertex D)) (subgraph : H ≤ NodeReduction.graph D)
    [Nonempty (Subgraph.FullPath D i H)] {M : ℕ} (hM : 0 < M)
    (x : NodeReduction.Vertex D → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) (buying rental : NodeReduction.Vertex D → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (data D i H subgraph hM x hx grid buying rental hb ha).flow =
      Subgraph.liftFlow D i H subgraph
        ((compactExecution D i H subgraph hM x hx grid buying rental).pathFlow hM) := by
  letI : Nonempty (Subgraph.SmallPath D i H) := Subgraph.smallPath_nonempty D i H subgraph
  change Subgraph.liftFlow D i H subgraph
    (executingGraphExcessData (Subgraph.graph D i H) (source D i) (target D i) hM
      (fun v => x v.val) (fun v => hx v.val) (fun v => grid v.val)
      (fun v => buying v.val) (fun v => rental v.val) (fun v => hb v.val) (fun v => ha v.val)).flow = _
  exact congrArg (Subgraph.liftFlow D i H subgraph)
    (executingGraphExcessData_flow_of_bounded (Subgraph.graph D i H) (source D i) (target D i)
      hM (fun v => x v.val) (fun v => hx v.val) (fun v => grid v.val) (fun v => cap v.val)
      (fun v => buying v.val) (fun v => rental v.val) (fun v => hb v.val) (fun v => ha v.val))

theorem data_price_eq_execution (D : GraphData) (i : Fin D.requestCount)
    (H : SimpleGraph (NodeReduction.Vertex D)) (subgraph : H ≤ NodeReduction.graph D)
    [Nonempty (Subgraph.FullPath D i H)] {M : ℕ} (hM : 0 < M)
    (x : NodeReduction.Vertex D → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) (buying rental : NodeReduction.Vertex D → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (data D i H subgraph hM x hx grid buying rental hb ha).price =
      extend D i (splitPrice (fun v => rental v.val)
        (compactExecution D i H subgraph hM x hx grid buying rental).potential) := by
  letI : Nonempty (Subgraph.SmallPath D i H) := Subgraph.smallPath_nonempty D i H subgraph
  change extend D i
    (executingGraphExcessData (Subgraph.graph D i H) (source D i) (target D i) hM
      (fun v => x v.val) (fun v => hx v.val) (fun v => grid v.val)
      (fun v => buying v.val) (fun v => rental v.val) (fun v => hb v.val) (fun v => ha v.val)).price = _
  exact congrArg (extend D i)
    (executingGraphExcessData_price_of_bounded (Subgraph.graph D i H) (source D i) (target D i)
      hM (fun v => x v.val) (fun v => hx v.val) (fun v => grid v.val) (fun v => cap v.val)
      (fun v => buying v.val) (fun v => rental v.val) (fun v => hb v.val) (fun v => ha v.val))

variable (D : GraphData)
  (graphs : Fin D.requestCount → SimpleGraph (NodeReduction.Vertex D))
  (subgraphs : ∀ i, graphs i ≤ NodeReduction.graph D)
  (buying : NodeReduction.Vertex D → ℤ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℤ)
  (hb : ∀ v, 0 ≤ buying v) (ha : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty (Subgraph.FullPath D i (graphs i))]

/-- The final sparse price equals the compact result's integer mask, extended
by zero.  Both sides retain the same first and second integral results. -/
theorem oracle_price_eq_execution (M : ℕ) (hM : 0 < M) (i : Fin D.requestCount)
    (x : NodeReduction.Vertex D → ℝ) (grid : ∀ v, OnGrid M (x v))
    (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) :
    ((oracle D graphs subgraphs buying rental hb ha M hM).solve i x grid bounds).price =
      extend D i (fun v =>
        ((compactExecution D i (graphs i) (subgraphs i) hM x
          (fun w => (bounds w).1) grid buying (rental i)).price v : ℝ)) := by
  let execution := compactExecution D i (graphs i) (subgraphs i) hM x
    (fun w => (bounds w).1) grid buying (rental i)
  funext v
  change (if 1 ≤ x v then 0 else
    (data D i (graphs i) (subgraphs i) hM x (fun w => (bounds w).1) grid
      buying (rental i) hb (ha i)).price v) = extend D i (fun w => (execution.price w : ℝ)) v
  rw [data_price_eq_execution D i (graphs i) (subgraphs i) hM x
    (fun w => (bounds w).1) grid (fun w => (bounds w).2)]
  by_cases retained : Retained D i v
  · simp only [extend, dif_pos retained]
    exact (execution.price_cast hM (fun w => grid w.val) ⟨v, retained⟩).symm
  · simp only [extend, dif_neg retained, ite_self]

theorem oracle_flow_eq_execution (M : ℕ) (hM : 0 < M) (i : Fin D.requestCount)
    (x : NodeReduction.Vertex D → ℝ) (grid : ∀ v, OnGrid M (x v))
    (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) :
    ((oracle D graphs subgraphs buying rental hb ha M hM).solve i x grid bounds).flow =
      Subgraph.liftFlow D i (graphs i) (subgraphs i)
        ((compactExecution D i (graphs i) (subgraphs i) hM x
          (fun w => (bounds w).1) grid buying (rental i)).pathFlow hM) :=
  data_flow_eq_execution D i (graphs i) (subgraphs i) hM x
    (fun w => (bounds w).1) grid (fun w => (bounds w).2) buying (rental i) hb (ha i)

/-- The load used by the sequential proof is exactly the directly computed
sum of the raw first result's two resource segments divided by `M`. -/
theorem oracle_load_eq_execution (M : ℕ) (hM : 0 < M) (i : Fin D.requestCount)
    (x : NodeReduction.Vertex D → ℝ) (grid : ∀ v, OnGrid M (x v))
    (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) (v : NodeReduction.Vertex D) :
    (graphResourceSystem graphs (fun i => .leaf i false) (fun i => .leaf i true)
      buying rental hb ha).load i
      (((oracle D graphs subgraphs buying rental hb ha M hM).solve i x grid bounds).flow) v =
    extend D i (fun w =>
      ((compactExecution D i (graphs i) (subgraphs i) hM x
        (fun u => (bounds u).1) grid buying (rental i)).throughput w : ℝ)) v := by
  let execution := compactExecution D i (graphs i) (subgraphs i) hM x
    (fun w => (bounds w).1) grid buying (rental i)
  rw [graphResourceSystem_load, oracle_flow_eq_execution]
  by_cases retained : Retained D i v
  · have node := Subgraph.liftFlow_nodeLoad D i (graphs i) (subgraphs i)
      (execution.pathFlow hM) ⟨v, retained⟩
    rw [node]
    simpa only [extend, dif_pos retained] using
      (execution.throughput_eq hM (fun w => (bounds w.val).1) (fun w => grid w.val)
        (fun w => hb w.val) (fun w => ha i w.val) ⟨v, retained⟩).symm
  · rw [Subgraph.liftFlow_nodeLoad_zero _ _ _ _ _ _ retained]
    simp only [extend, dif_neg retained]

include hb ha in
/-- Closed one-request primal--dual correctness for the actual compact data:
throughputs are read from the first integral result, and masked prices are
the traversal of the second result on that same first result's residual input. -/
theorem compact_primal_dual (M : ℕ) (hM : 0 < M) (i : Fin D.requestCount)
    (x : NodeReduction.Vertex D → ℝ) (grid : ∀ v, OnGrid M (x v))
    (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) :
    let execution := compactExecution D i (graphs i) (subgraphs i) hM x
      (fun w => (bounds w).1) grid buying (rental i)
    let throughput := extend D i (fun v => (execution.throughput v : ℝ))
    let price := extend D i (fun v => (execution.price v : ℝ))
    (∑ v, ((rental i v : ℝ) * throughput v +
      (buying v : ℝ) * max (throughput v - x v) 0)) =
      graphDistance (graphs i) (.leaf i false) (.leaf i true)
        (fun v => (rental i v : ℝ) + price v) - ∑ v, price v * x v := by
  have identity := ((oracle D graphs subgraphs buying rental hb ha M hM).solve i x grid bounds).primal_dual
  rw [graphResourceSystem_distance, oracle_price_eq_execution] at identity
  unfold ResourceSystem.excessCost at identity
  simp_rw [oracle_load_eq_execution] at identity
  exact identity

end BuyAtBulkTight.Solver.Sequential.SparseSubdivision

#print axioms BuyAtBulkTight.Solver.Sequential.SparseSubdivision.oracle_price_eq_execution
#print axioms BuyAtBulkTight.Solver.Sequential.SparseSubdivision.compact_primal_dual
