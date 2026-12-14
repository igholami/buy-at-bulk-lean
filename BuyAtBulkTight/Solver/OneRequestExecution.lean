import BuyAtBulkTight.Solver.OneRequestExecutionDual
import BuyAtBulkTight.Solver.OneRequestExecutionPaths
import BuyAtBulkTight.Solver.OneRequestExecutionMethod

set_option autoImplicit false

/-!
# The two-result compact one-request composition

The first invocation uses the paper's perturbed split network.  The second
uses the residual recovery network of that exact first integer arc result.
The returned data retain both identified results; throughputs are obtained
directly from the first result's two resource segments, and prices are the
integer label traversal of the second result followed by the saturation mask.
The designated path decoder appears only in the semantic refinement proofs.

`IntegralMethod` is a parametric interface for replacing the proved
mathematical optimum selection with an implemented solver.  `run` closes
that interface using the existing integral-optimum theorem.  Neither this
noncomputable selection nor the interface-invocation counter is a machine
running-time theorem.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution

open scoped BigOperators

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance executionDecEq : DecidableEq V := Classical.decEq _
local instance executionDecRel : DecidableRel G.Adj := Classical.decRel _

/-- Only the compact first and second integral results are retained.  The
type of the second result fixes the residual input to the first result. -/
structure Result (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ) (s t : V) where
  first : (perturbedSplitNetwork G M x buying rental s t).IntegralFlowResult
  second : ((splitNetwork G M x buying rental s t).recoveryNetwork
    (fun a => (first.flow a : ℝ))).IntegralFlowResult

/-- The two invocations and their actual data dependency.  Path decoding and
canonical relifting do not occur in this state transition. -/
def runWithState (method : IntegralMethod) {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (path : G.Path s t) :
    StateM ℕ (Result G M x buying rental s t) := do
  let first ← invokeIntegral method (perturbedSplitNetwork G M x buying rental s t)
    ⟨liftedFlow G M x (UnitFlow.dirac path),
      liftedFlow_feasible G hM x hx grid buying rental _⟩
  let N := splitNetwork G M x buying rental s t
  let raw := fun a => (first.flow a : ℝ)
  let second ← invokeIntegral method (N.recoveryNetwork raw)
    ⟨_, (N.recoveryResidual raw).shortestRoutingNetwork_start_feasible⟩
  return ⟨first, second⟩

theorem runWithState_calls (method : IntegralMethod) {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (path : G.Path s t) (calls : ℕ) :
    (runWithState G method hM x hx grid buying rental path calls).2 = calls + 2 := rfl

def runWith (method : IntegralMethod) {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (path : G.Path s t) : Result G M x buying rental s t :=
  (runWithState G method hM x hx grid buying rental path 0).1

/-- Closed mathematical composition of the two proved integral selections. -/
def run {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (path : G.Path s t) : Result G M x buying rental s t :=
  runWith G provedIntegralMethod hM x hx grid buying rental path

namespace Result

variable {G} {M : ℕ} {x : V → ℝ} {buying rental : V → ℤ}
  (result : Result G M x buying rental s t)

/-- Proof-side decoding is fixed by the first integer result. -/
def pathFlow (hM : 0 < M) : UnitFlow (G.Path s t) :=
  decodedPaths G hM x buying rental result.first.flow result.first.optimal.1

theorem pathFlow_spec (hM : 0 < M) :
    (∀ p, OnGrid M ((result.pathFlow hM).mass p)) ∧
    (Finset.univ.filter fun p => (result.pathFlow hM).mass p ≠ 0).card ≤
      Fintype.card G.Dart + 1 ∧
    (∀ u v, (result.pathFlow hM).transport G u v ≤
      (projectedTransport G M result.first.flow u v : ℝ)) ∧
    ∀ v, (result.pathFlow hM).nodeLoad G v ≤ (projectedNode G M result.first.flow v : ℝ) :=
  decodedPaths_spec G hM x buying rental result.first.flow result.first.optimal.1

theorem restoredOptimal (hM : 0 < M) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) :
    (splitNetwork G M x buying rental s t).Optimal (fun a => (result.first.flow a : ℝ)) := by
  apply (splitNetwork G M x buying rental s t).original_optimal_of_perturbed (2 * M)
    (fun _ => rfl) _ result.first.flow result.first.optimal
  intro a
  simpa only [splitNetwork, Nat.cast_mul, Nat.cast_ofNat] using
    (splitCapacity_bounds_for_perturbation G hM x grid cap a).2

theorem acyclic (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (splitNetwork G M x buying rental s t).SupportAcyclic
      (fun a => (result.first.flow a : ℝ)) :=
  (splitNetwork G M x buying rental s t).perturbed_optimal_support_acyclic (2 * M)
    (fun _ => rfl) (splitCost_nonnegative_for_perturbation G buying rental hb ha)
    _ result.first.optimal

theorem projection_exact (hM : 0 < M) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (∀ v, (M : ℝ) * (result.pathFlow hM).nodeLoad G v =
      (result.first.flow (.inl (v, false)) : ℝ) + (result.first.flow (.inl (v, true)) : ℝ)) ∧
    ∀ d : G.Dart, (M : ℝ) * (result.pathFlow hM).transport G d.fst d.snd =
      (result.first.flow (.inr d) : ℝ) :=
  perturbed_projection_exact G hM x hx grid buying rental hb ha result.first.flow
    result.first.optimal (result.pathFlow hM) (result.pathFlow_spec hM).2.2.1
    (result.pathFlow_spec hM).2.2.2

theorem arc_bound (hM : 0 < M) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v)
    (a : SplitArc G) : 0 ≤ result.first.flow a ∧ result.first.flow a ≤ (M : ℤ) :=
  raw_arc_le_required G hM x buying rental result.first.flow result.first.optimal.1
    (result.pathFlow hM) (result.projection_exact hM hx grid hb ha).1
    (result.projection_exact hM hx grid hb ha).2 a

/-- This rational is computed directly from the two original resource arcs. -/
def throughput (v : V) : ℚ := projectedNode G M result.first.flow v

theorem throughput_eq (hM : 0 < M) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v)
    (v : V) : (result.throughput v : ℝ) = (result.pathFlow hM).nodeLoad G v := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have equality := (result.projection_exact hM hx grid hb ha).1 v
  simp only [throughput, projectedNode, Rat.cast_div, Rat.cast_add,
    Rat.cast_intCast, Rat.cast_natCast]
  apply (div_eq_iff hm).mpr
  simpa only [mul_comm] using equality.symm

/-- The actual second result is traversed on the residual graph of the raw
first result.  There is no path decoder or relift in this expression. -/
def potential (v : SplitVertex V) : ℤ :=
  (splitNetwork G M x buying rental s t).recoveredPotential
    (fun a => (result.first.flow a : ℝ)) result.second.flow v

def recovery (hM : 0 < M) (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2) :
    (splitNetwork G M x buying rental s t).PotentialRecovery
      (fun a => (result.first.flow a : ℝ)) :=
  (splitNetwork G M x buying rental s t).recoveryOfIntegralResult _
    (result.restoredOptimal hM grid cap) result.second

@[simp] theorem recovery_routing (hM : 0 < M) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) : (result.recovery hM grid cap).routing = result.second.flow := rfl

def rawPrice (v : V) : ℤ :=
  max (result.potential (v, false) - result.potential (v, true) - rental v) 0

theorem rawPrice_cast (v : V) :
    (result.rawPrice v : ℝ) = splitPrice rental result.potential v := by
  simp only [rawPrice, splitPrice, splitDifference, excessPrice,
    Int.cast_max, Int.cast_sub, Int.cast_zero]

/-- The saturation test compares integer opening units with `M`. -/
def price (v : V) : ℤ :=
  if M ≤ openingUnits M x v then 0 else result.rawPrice v

theorem openingUnits_saturated_iff (hM : 0 < M) (grid : ∀ v, OnGrid M (x v)) (v : V) :
    M ≤ openingUnits M x v ↔ 1 ≤ x v := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← Nat.cast_le (α := ℝ), openingUnits_cast hM x grid v]
  simpa only [mul_one] using (mul_le_mul_iff_right₀ hm :
    (M : ℝ) * 1 ≤ (M : ℝ) * x v ↔ 1 ≤ x v)

theorem price_cast (hM : 0 < M) (grid : ∀ v, OnGrid M (x v)) (v : V) :
    (result.price v : ℝ) = if 1 ≤ x v then 0 else splitPrice rental result.potential v := by
  simp only [price, openingUnits_saturated_iff hM grid v,
    Int.cast_ite, Int.cast_zero, result.rawPrice_cast]

theorem raw_identity [Nonempty (G.Path s t)] (hM : 0 < M) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (∀ v, 0 ≤ splitPrice rental result.potential v ∧
      splitPrice rental result.potential v ≤ (buying v : ℝ)) ∧
    graphExcessCost G buying rental x (result.pathFlow hM) =
      graphDistance G s t (fun v => (rental v : ℝ) + splitPrice rental result.potential v) -
        ∑ v, splitPrice rental result.potential v * x v := by
  have exact_flow := result.projection_exact hM hx grid hb ha
  have bound : ∀ a, (result.first.flow a : ℝ) ≤ M := by
    intro a
    exact_mod_cast (result.arc_bound hM hx grid hb ha a).2
  have forward := (result.recovery hM grid cap).forward
  have reverse : ∀ a, (0 : ℝ) < result.first.flow a →
      splitCost G buying rental a ≤ result.potential (splitTail G a) -
        result.potential (splitHead G a) := by
    intro a used
    apply (result.recovery hM grid cap).reverse a
    simpa only [splitNetwork, Int.cast_zero] using used
  exact graph_excess_of_raw_potential G hM x hx grid buying rental hb result.first.flow
    result.first.optimal.1 (result.pathFlow hM) exact_flow.1 exact_flow.2 bound
    result.potential forward reverse

end Result

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution

#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.run
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Result.raw_identity
