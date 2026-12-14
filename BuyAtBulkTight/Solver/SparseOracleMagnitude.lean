import BuyAtBulkTight.Solver.SparseRestrictedOracle
import BuyAtBulkTight.Solver.PerturbedFlowSplit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Input data of the actual sparse, deleted, rounded request networks

The graph and coefficients below are exactly those passed by
`SparseRestricted.roundedOracle` through `SparseSubdivision.data` to the
one-request graph oracle. The deletion threshold is `h*L`; coefficient
rounding then gives integer prices in `[0,h*Q]`, without a separate bounded
price hypothesis.

Both the perturbed first network and the auxiliary potential-recovery
network have explicit linear size bounds in the original graph. Their
integer input bounds are proved for every maintained grid opening. These
are mathematical input-data bounds, with no assertion about running time.
-/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential

theorem integerCoefficient_natAbs_le (Q h : ℕ) {L a : ℝ} (hL : 0 < L)
    (bound : a ≤ (h : ℝ) * L) :
    (integerCoefficient Q L a).natAbs ≤ h * Q := by
  have realBound := roundedCoefficient_bounded Q h hL bound
  change (⌈(Q : ℝ) * a / L⌉₊ : ℝ) ≤ (h : ℝ) * Q at realBound
  change (Int.ofNat ⌈(Q : ℝ) * a / L⌉₊).natAbs ≤ h * Q
  change ⌈(Q : ℝ) * a / L⌉₊ ≤ h * Q
  exact_mod_cast realBound

namespace SparseRestricted
open BuyAtBulk
attribute [local instance] Classical.propDecidable
local instance magnitudeFullDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance magnitudeFullDecRel (D : GraphData)
    (G : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel G.Adj := Classical.decRel _
local instance magnitudeSmallDecEq (D : GraphData) (i : Fin D.requestCount) :
    DecidableEq (SparseSubdivision.Carrier D i) := Classical.decEq _

variable (D : GraphData)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)

abbrev requestVertexCount : ℕ :=
  Fintype.card D.Vertex + D.graph.edgeFinset.card + 2

abbrev requestArcBound : ℕ :=
  2 * Fintype.card D.Vertex + 6 * D.graph.edgeFinset.card + 8

abbrev recoveryArcBound : ℕ :=
  6 * Fintype.card D.Vertex + 14 * D.graph.edgeFinset.card + 20

/-- The induced sparse carrier of the actual expensive-resource deletion. -/
def requestGraph (L : ℝ) (i : Fin D.requestCount) :
    SimpleGraph (SparseSubdivision.Carrier D i) :=
  SparseSubdivision.Subgraph.graph D i
    (RestrictedNodeSystem.retainedGraphs (fun _ => NodeReduction.graph D)
      buying rental ((D.requestCount : ℝ) * L) i)

local instance magnitudeRequestDecRel (L : ℝ) (i : Fin D.requestCount) :
    DecidableRel (requestGraph D buying rental L i).Adj := Classical.decRel _

abbrev requestSystem (L : ℝ) :=
  (original D buying rental hb hc).restrictedSystem ((D.requestCount : ℝ) * L)

def requestBuying (Q : ℕ) (L : ℝ) (i : Fin D.requestCount)
    (v : SparseSubdivision.Carrier D i) : ℤ :=
  integerCoefficient Q L ((requestSystem D buying rental hb hc L).buying v.val)

def requestRental (Q : ℕ) (L : ℝ) (i : Fin D.requestCount)
    (v : SparseSubdivision.Carrier D i) : ℤ :=
  integerCoefficient Q L ((requestSystem D buying rental hb hc L).rental i v.val)

/-- Restored costs, on the exact graph used by the sparse request oracle. -/
def requestNetwork (Q : ℕ) (L : ℝ) (M : ℕ)
    (x : NodeReduction.Vertex D → ℝ) (i : Fin D.requestCount) :=
  splitNetwork (requestGraph D buying rental L i) M (fun v => x v.val)
    (requestBuying D buying rental hb hc Q L i)
    (requestRental D buying rental hb hc Q L i)
    (SparseSubdivision.source D i) (SparseSubdivision.target D i)

/-- The first MCF input, including the paper's positive integer perturbation. -/
def firstRequestNetwork (Q : ℕ) (L : ℝ) (M : ℕ)
    (x : NodeReduction.Vertex D → ℝ) (i : Fin D.requestCount) :=
  perturbedSplitNetwork (requestGraph D buying rental L i) M (fun v => x v.val)
    (requestBuying D buying rental hb hc Q L i)
    (requestRental D buying rental hb hc Q L i)
    (SparseSubdivision.source D i) (SparseSubdivision.target D i)

/-- Coordinatewise input bounds, including all integer lower bounds. -/
def NetworkInputBounds {V A : Type*} (N : FiniteNetwork V A)
    (capacityBound costBound demandBound : ℕ) : Prop :=
  (∀ e, N.lower e = 0 ∧ 0 ≤ N.upper e ∧
    (N.upper e).natAbs ≤ capacityBound ∧ (N.cost e).natAbs ≤ costBound) ∧
  ∀ v, (N.demand v).natAbs ≤ demandBound

theorem request_coefficients_bounded (Q : ℕ) {L : ℝ} (hL : 0 < L)
    (i : Fin D.requestCount) :
    (∀ v, 0 ≤ requestBuying D buying rental hb hc Q L i v ∧
      (requestBuying D buying rental hb hc Q L i v).natAbs ≤ D.requestCount * Q) ∧
    ∀ v, 0 ≤ requestRental D buying rental hb hc Q L i v ∧
      (requestRental D buying rental hb hc Q L i v).natAbs ≤ D.requestCount * Q := by
  -- The masks themselves give this bound even when a deleted graph has no
  -- path, so input-size statements need no extra feasibility assumption.
  have bounds :
      (∀ v, (requestSystem D buying rental hb hc L).buying v ≤ (D.requestCount : ℝ) * L) ∧
      ∀ j v, (requestSystem D buying rental hb hc L).rental j v ≤ (D.requestCount : ℝ) * L := by
    constructor
    · intro v
      change (if buying v ≤ (D.requestCount : ℝ) * L then buying v else 0) ≤ _
      split_ifs with bound
      · exact bound
      · exact mul_nonneg (Nat.cast_nonneg _) hL.le
    · intro j v
      change (if rental j v ≤ (D.requestCount : ℝ) * L then rental j v else 0) ≤ _
      split_ifs with bound
      · exact bound
      · exact mul_nonneg (Nat.cast_nonneg _) hL.le
  constructor
  · intro v
    exact ⟨integerCoefficient_nonneg _ _ _,
      integerCoefficient_natAbs_le Q D.requestCount hL (bounds.1 v.val)⟩
  · intro v
    exact ⟨integerCoefficient_nonneg _ _ _,
      integerCoefficient_natAbs_le Q D.requestCount hL (bounds.2 i v.val)⟩

theorem requestGraph_card (i : Fin D.requestCount) :
    Fintype.card (SparseSubdivision.Carrier D i) = requestVertexCount D :=
  SparseSubdivision.carrier_card D i

theorem requestGraph_dart_card_le (L : ℝ) (i : Fin D.requestCount) :
    Fintype.card (requestGraph D buying rental L i).Dart ≤
      4 * D.graph.edgeFinset.card + 4 :=
  SparseSubdivision.Subgraph.dart_card_le D i _
    (retained_subgraph D buying rental ((D.requestCount : ℝ) * L) i)

theorem requestGraph_split_arc_card_le (L : ℝ) (i : Fin D.requestCount) :
    Fintype.card (SplitArc (requestGraph D buying rental L i)) ≤ requestArcBound D := by
  have darts := requestGraph_dart_card_le D buying rental L i
  simp only [SplitArc, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    requestGraph_card]
  dsimp only [requestVertexCount, requestArcBound]
  omega

theorem requestNetwork_size (Q : ℕ) (L : ℝ) (M : ℕ)
    (x : NodeReduction.Vertex D → ℝ) (i : Fin D.requestCount) :
    (requestNetwork D buying rental hb hc Q L M x i).toInstance.n =
      2 * requestVertexCount D ∧
    (requestNetwork D buying rental hb hc Q L M x i).toInstance.m ≤ requestArcBound D := by
  constructor
  · simp only [FiniteNetwork.toInstance_n, SplitVertex, Fintype.card_prod,
      Fintype.card_bool, requestGraph_card, Nat.mul_comm]
  · simpa only [FiniteNetwork.toInstance_m] using
      requestGraph_split_arc_card_le D buying rental L i

theorem firstRequestNetwork_size (Q : ℕ) (L : ℝ) (M : ℕ)
    (x : NodeReduction.Vertex D → ℝ) (i : Fin D.requestCount) :
    (firstRequestNetwork D buying rental hb hc Q L M x i).toInstance.n =
      2 * requestVertexCount D ∧
    (firstRequestNetwork D buying rental hb hc Q L M x i).toInstance.m ≤ requestArcBound D := by
  constructor
  · simp only [FiniteNetwork.toInstance_n, SplitVertex, Fintype.card_prod,
      Fintype.card_bool, requestGraph_card, Nat.mul_comm]
  · simpa only [FiniteNetwork.toInstance_m] using
      requestGraph_split_arc_card_le D buying rental L i

theorem requestNetwork_input_magnitudes (Q : ℕ) {L : ℝ} (hL : 0 < L)
    {M : ℕ} (hM : 0 < M) (x : NodeReduction.Vertex D → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2) (i : Fin D.requestCount) :
    NetworkInputBounds (requestNetwork D buying rental hb hc Q L M x i)
      (2 * M) (2 * (D.requestCount * Q)) M := by
  have coefficients := request_coefficients_bounded D buying rental hb hc Q hL i
  constructor
  · intro e
    have capacity := And.intro
      (splitCapacity_nonnegative (requestGraph D buying rental L i) M (fun v => x v.val) e)
      (splitCapacity_le (requestGraph D buying rental L i) hM (fun v => x v.val)
        (fun v => grid v.val) (fun v => cap v.val) e)
    refine ⟨rfl, capacity.1, ?_, ?_⟩
    · change (splitCapacity (requestGraph D buying rental L i) M (fun v => x v.val) e).natAbs ≤ 2 * M
      have bound : ((splitCapacity (requestGraph D buying rental L i) M
          (fun v => x v.val) e).natAbs : ℤ) ≤ (2 * M : ℕ) := by
        rw [Int.natAbs_of_nonneg capacity.1]
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using capacity.2
      exact_mod_cast bound
    · exact splitCost_natAbs_le (requestGraph D buying rental L i) _ _
        (D.requestCount * Q) (fun v => (coefficients.1 v).2)
        (fun v => (coefficients.2 v).2) e
  · intro v
    change (splitDemand M (SparseSubdivision.source D i) (SparseSubdivision.target D i) v).natAbs ≤ M
    have bound : ((splitDemand M (SparseSubdivision.source D i)
        (SparseSubdivision.target D i) v).natAbs : ℤ) ≤ (M : ℤ) := by
      rw [Int.natCast_natAbs]
      exact splitDemand_abs_le M (SparseSubdivision.source D i) (SparseSubdivision.target D i) v
    exact_mod_cast bound

theorem firstRequestNetwork_input_magnitudes (Q : ℕ) {L : ℝ} (hL : 0 < L)
    {M : ℕ} (hM : 0 < M) (x : NodeReduction.Vertex D → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2) (i : Fin D.requestCount) :
    NetworkInputBounds (firstRequestNetwork D buying rental hb hc Q L M x i)
      (2 * M) ((2 * M * requestArcBound D + 1) * (2 * (D.requestCount * Q)) + 1) M := by
  have inputs := requestNetwork_input_magnitudes D buying rental hb hc Q hL hM x grid cap i
  refine ⟨fun e => ⟨(inputs.1 e).1, (inputs.1 e).2.1, (inputs.1 e).2.2.1, ?_⟩,
    inputs.2⟩
  have cost := (requestNetwork D buying rental hb hc Q L M x i).perturbed_cost_natAbs_le
    (2 * M) (2 * (D.requestCount * Q)) (fun a => (inputs.1 a).2.2.2) e
  apply cost.trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ (requestGraph_split_arc_card_le D buying rental L i)

theorem requestRecovery_input_magnitudes (Q : ℕ) {L : ℝ} (hL : 0 < L)
    (M : ℕ) (x : NodeReduction.Vertex D → ℝ) (i : Fin D.requestCount)
    (flow : SplitArc (requestGraph D buying rental L i) → ℝ) :
    let N := requestNetwork D buying rental hb hc Q L M x i
    (N.recoveryNetwork flow).toInstance.n = 2 * requestVertexCount D + 1 ∧
    (N.recoveryNetwork flow).toInstance.m ≤ recoveryArcBound D ∧
    NetworkInputBounds (N.recoveryNetwork flow)
      (2 * requestVertexCount D + 1) (2 * (D.requestCount * Q))
      (2 * requestVertexCount D + 1) := by
  have coefficients := request_coefficients_bounded D buying rental hb hc Q hL i
  have inputs := splitNetwork_recovery_input_magnitudes
    (requestGraph D buying rental L i) M (fun v => x v.val)
    (requestBuying D buying rental hb hc Q L i)
    (requestRental D buying rental hb hc Q L i) (D.requestCount * Q)
    (fun v => (coefficients.1 v).2) (fun v => (coefficients.2 v).2) flow
    (s := SparseSubdivision.source D i) (t := SparseSubdivision.target D i)
  rw [requestGraph_card] at inputs
  refine ⟨?_, ?_, inputs.2.2⟩
  · simpa only [FiniteNetwork.toInstance_n, Fintype.card_fin] using inputs.1
  · have arcs := requestGraph_split_arc_card_le D buying rental L i
    have vertices := (requestNetwork_size D buying rental hb hc Q L M x i).1
    simp only [FiniteNetwork.toInstance_m, Fintype.card_fin]
    rw [vertices]
    dsimp only [requestVertexCount, requestArcBound, recoveryArcBound] at arcs ⊢
    omega

/-- A maintained opening supplies all grid/range premises. The second input
bounds hold for every flow, hence for the exact path lift retained by the
one-request oracle. No bounded-coefficient or flow-oracle premise is used. -/
theorem roundedOracle_input_contract (Q : ℕ) {L : ℝ} (hL : 0 < L)
    (c : Parameters) (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) :
    let first := firstRequestNetwork D buying rental hb hc Q L c.denominator x.value i
    first.toInstance.n = 2 * requestVertexCount D ∧
    first.toInstance.m ≤ requestArcBound D ∧
    NetworkInputBounds first (2 * c.denominator)
      ((2 * c.denominator * requestArcBound D + 1) * (2 * (D.requestCount * Q)) + 1)
      c.denominator ∧
    ∀ flow : SplitArc (requestGraph D buying rental L i) → ℝ,
      let second := (requestNetwork D buying rental hb hc Q L c.denominator x.value i).recoveryNetwork flow
      second.toInstance.n = 2 * requestVertexCount D + 1 ∧
      second.toInstance.m ≤ recoveryArcBound D ∧
      NetworkInputBounds second (2 * requestVertexCount D + 1)
        (2 * (D.requestCount * Q)) (2 * requestVertexCount D + 1) := by
  have size := firstRequestNetwork_size D buying rental hb hc Q L c.denominator x.value i
  exact ⟨size.1, size.2,
    firstRequestNetwork_input_magnitudes D buying rental hb hc Q hL c.positive
      x.value x.grid (fun v => (x.bounded c v).2) i,
    requestRecovery_input_magnitudes D buying rental hb hc Q hL c.denominator x.value i⟩

section ActualRecovery

variable (L : ℝ)
  [paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
    ((D.requestCount : ℝ) * L) i)]

include paths in
theorem requestGraph_path_nonempty (i : Fin D.requestCount) :
    Nonempty ((requestGraph D buying rental L i).Path
      (SparseSubdivision.source D i) (SparseSubdivision.target D i)) := by
  let H := RestrictedNodeSystem.retainedGraphs (fun _ => NodeReduction.graph D)
    buying rental ((D.requestCount : ℝ) * L) i
  let _ : Nonempty (SparseSubdivision.Subgraph.FullPath D i H) :=
    RestrictedNodeSystem.retained_path_nonempty (fun _ => NodeReduction.graph D)
      (fun i => .leaf i false) (fun i => .leaf i true)
      buying rental hb hc ((D.requestCount : ℝ) * L) i
  exact SparseSubdivision.Subgraph.smallPath_nonempty D i H
    (retained_subgraph D buying rental ((D.requestCount : ℝ) * L) i)

/-- The identified two-result compact computation used by the bounded
branch inside `SparseSubdivision.data`. -/
def requestExecution (Q : ℕ) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) := by
  letI := requestGraph_path_nonempty D buying rental hb hc L i
  exact graphExecution (requestGraph D buying rental L i)
    (SparseSubdivision.source D i) (SparseSubdivision.target D i) c.positive
    (fun v => x.value v.val) (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (requestBuying D buying rental hb hc Q L i)
    (requestRental D buying rental hb hc Q L i)

/-- The semantic path view invoked inside `SparseSubdivision.data`. -/
def requestPathData (Q : ℕ) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) := by
  letI := requestGraph_path_nonempty D buying rental hb hc L i
  exact executingGraphExcessData (requestGraph D buying rental L i)
    (SparseSubdivision.source D i) (SparseSubdivision.target D i) c.positive
    (fun v => x.value v.val) (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (requestBuying D buying rental hb hc Q L i)
    (requestRental D buying rental hb hc Q L i)
    (fun _ => integerCoefficient_nonneg _ _ _) (fun _ => integerCoefficient_nonneg _ _ _)

/-- The exact second result and traversal, on the raw first integral result.
The semantic path decoder does not enter this residual-network input. -/
def requestRecovery (Q : ℕ) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) :
    (requestNetwork D buying rental hb hc Q L c.denominator x.value i).PotentialRecovery
      (fun a => ((requestExecution D buying rental hb hc L Q c x i).first.flow a : ℝ)) :=
  (requestExecution D buying rental hb hc L Q c x i).recovery c.positive
    (fun v => x.grid v.val) (fun v => (x.bounded c v.val).2)

/-- This is the returned small-graph flow before the already-proved path
transport back to the full resource system. -/
theorem requestPathData_flow_eq_graphExcessData (Q : ℕ) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) :
    letI := requestGraph_path_nonempty D buying rental hb hc L i
    (executingGraphExcessData (requestGraph D buying rental L i)
      (SparseSubdivision.source D i) (SparseSubdivision.target D i) c.positive
      (fun v => x.value v.val) (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
      (requestBuying D buying rental hb hc Q L i)
      (requestRental D buying rental hb hc Q L i)
      (fun _ => integerCoefficient_nonneg _ _ _) (fun _ => integerCoefficient_nonneg _ _ _)).flow =
        (requestPathData D buying rental hb hc L Q c x i).flow := rfl

theorem requestPathData_flow_eq_execution (Q : ℕ) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) :
    letI := requestGraph_path_nonempty D buying rental hb hc L i
    (requestPathData D buying rental hb hc L Q c x i).flow =
      (requestExecution D buying rental hb hc L Q c x i).pathFlow c.positive := by
  letI := requestGraph_path_nonempty D buying rental hb hc L i
  exact executingGraphExcessData_flow_of_bounded (requestGraph D buying rental L i)
    (SparseSubdivision.source D i) (SparseSubdivision.target D i) c.positive
    (fun v => x.value v.val) (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (fun v => (x.bounded c v.val).2)
    (requestBuying D buying rental hb hc Q L i)
    (requestRental D buying rental hb hc Q L i)
    (fun _ => integerCoefficient_nonneg _ _ _) (fun _ => integerCoefficient_nonneg _ _ _)

/-- The second input and every stored intermediate label of the actual
selected recovery have polynomial magnitudes in the explicit parameters. -/
theorem roundedOracle_actual_recovery_bounds (Q : ℕ) (hL : 0 < L) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) :
    let N := requestNetwork D buying rental hb hc Q L c.denominator x.value i
    let flow := fun a => ((requestExecution D buying rental hb hc L Q c x i).first.flow a : ℝ)
    let recovery := requestRecovery D buying rental hb hc L Q c x i
    (N.recoveryNetwork flow).toInstance.n = 2 * requestVertexCount D + 1 ∧
    (N.recoveryNetwork flow).toInstance.m ≤ recoveryArcBound D ∧
    NetworkInputBounds (N.recoveryNetwork flow) (2 * requestVertexCount D + 1)
      (2 * (D.requestCount * Q)) (2 * requestVertexCount D + 1) ∧
    (∀ v, (N.recoveredPotential flow recovery.routing v).natAbs ≤
      4 * requestVertexCount D * (D.requestCount * Q)) ∧
    ∀ (fuel : ℕ) (v : Fin (N.recoveryGraph flow).n),
      ((MinCostFlow.Scaling.Circulation.LabelState.run fuel
        ((N.recoveryGraph flow).initialLabelState recovery.routing
          (Fin.last N.toInstance.n))).1.labels v).natAbs ≤
        4 * requestVertexCount D * (D.requestCount * Q) := by
  let N := requestNetwork D buying rental hb hc Q L c.denominator x.value i
  let flow := fun a => ((requestExecution D buying rental hb hc L Q c x i).first.flow a : ℝ)
  let recovery := requestRecovery D buying rental hb hc L Q c x i
  have inputs := requestRecovery_input_magnitudes D buying rental hb hc Q hL
    c.denominator x.value i flow
  have coefficients := request_coefficients_bounded D buying rental hb hc Q hL i
  have costs : ∀ e, (N.cost e).natAbs ≤ 2 * (D.requestCount * Q) :=
    splitCost_natAbs_le (requestGraph D buying rental L i) _ _ (D.requestCount * Q)
      (fun v => (coefficients.1 v).2) (fun v => (coefficients.2 v).2)
  have cardinal : Fintype.card (SplitVertex (SparseSubdivision.Carrier D i)) *
      (2 * (D.requestCount * Q)) = 4 * requestVertexCount D * (D.requestCount * Q) := by
    simp only [SplitVertex, Fintype.card_prod, Fintype.card_bool, requestGraph_card]
    ring
  refine ⟨inputs.1, inputs.2.1, inputs.2.2, ?_, ?_⟩
  · intro v
    exact (recovery.recoveredPotential_natAbs_le (2 * (D.requestCount * Q)) costs v).trans_eq cardinal
  · intro fuel v
    exact (recovery.all_partial_run_label_natAbs_le (2 * (D.requestCount * Q)) costs
      fuel v).trans_eq cardinal

end ActualRecovery

end SparseRestricted
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_input_contract
#print axioms BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_actual_recovery_bounds
