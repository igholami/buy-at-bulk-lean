import BuyAtBulkTight.Solver.OneRequestExecutionRecovery
import BuyAtBulkTight.Solver.PerturbedFlow

set_option autoImplicit false

/-!
# Transporting one actual flow and its labels through an explicit encoding

The equivalences describe the meaning of existing vertex and arc indices.
Transport only changes the proof-side interpretation of the one returned
array; it does not invoke a solver again or identify outputs of two runs.
Feasibility, real-cost optimality, perturbation and residual label
inequalities are preserved exactly.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableNetworkIsomorphism

open scoped BigOperators

structure Iso {V A W B : Type*} (N : FiniteNetwork V A) (K : FiniteNetwork W B) where
  vertex : V ≃ W
  arc : A ≃ B
  tail : ∀ a, K.tail (arc a) = vertex (N.tail a)
  head : ∀ a, K.head (arc a) = vertex (N.head a)
  lower : ∀ a, K.lower (arc a) = N.lower a
  upper : ∀ a, K.upper (arc a) = N.upper a
  cost : ∀ a, K.cost (arc a) = N.cost a
  demand : ∀ v, K.demand (vertex v) = N.demand v

def reindex {V A W B : Type*} (N : FiniteNetwork V A) (vertex : V ≃ W) (arc : A ≃ B) :
    FiniteNetwork W B where
  tail := fun b => vertex (N.tail (arc.symm b))
  head := fun b => vertex (N.head (arc.symm b))
  lower := fun b => N.lower (arc.symm b)
  upper := fun b => N.upper (arc.symm b)
  cost := fun b => N.cost (arc.symm b)
  demand := fun w => N.demand (vertex.symm w)

def reindexIso {V A W B : Type*} (N : FiniteNetwork V A) (vertex : V ≃ W) (arc : A ≃ B) :
    Iso N (reindex N vertex arc) where
  vertex := vertex
  arc := arc
  tail := fun _ => by simp only [reindex, Equiv.symm_apply_apply]
  head := fun _ => by simp only [reindex, Equiv.symm_apply_apply]
  lower := fun _ => by simp only [reindex, Equiv.symm_apply_apply]
  upper := fun _ => by simp only [reindex, Equiv.symm_apply_apply]
  cost := fun _ => by simp only [reindex, Equiv.symm_apply_apply]
  demand := fun _ => by simp only [reindex, Equiv.symm_apply_apply]

namespace Iso

variable {V A W B : Type*} {N : FiniteNetwork V A} {K : FiniteNetwork W B} (iso : Iso N K)

def trans {X C : Type*} {L : FiniteNetwork X C} (other : Iso K L) : Iso N L where
  vertex := iso.vertex.trans other.vertex
  arc := iso.arc.trans other.arc
  tail := fun _ => by simp only [Equiv.trans_apply, other.tail, iso.tail]
  head := fun _ => by simp only [Equiv.trans_apply, other.head, iso.head]
  lower := fun _ => by simp only [Equiv.trans_apply, other.lower, iso.lower]
  upper := fun _ => by simp only [Equiv.trans_apply, other.upper, iso.upper]
  cost := fun _ => by simp only [Equiv.trans_apply, other.cost, iso.cost]
  demand := fun _ => by simp only [Equiv.trans_apply, other.demand, iso.demand]

def symm : Iso K N where
  vertex := iso.vertex.symm
  arc := iso.arc.symm
  tail := fun b => by simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    (congrArg iso.vertex.symm (iso.tail (iso.arc.symm b))).symm
  head := fun b => by simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    (congrArg iso.vertex.symm (iso.head (iso.arc.symm b))).symm
  lower := fun b => by simpa only [Equiv.apply_symm_apply] using (iso.lower (iso.arc.symm b)).symm
  upper := fun b => by simpa only [Equiv.apply_symm_apply] using (iso.upper (iso.arc.symm b)).symm
  cost := fun b => by simpa only [Equiv.apply_symm_apply] using (iso.cost (iso.arc.symm b)).symm
  demand := fun w => by simpa only [Equiv.apply_symm_apply] using (iso.demand (iso.vertex.symm w)).symm

def transportFlow {R : Type*} (flow : A → R) : B → R := fun b => flow (iso.arc.symm b)

@[simp] theorem transportFlow_arc {R : Type*} (flow : A → R) (a : A) :
    iso.transportFlow flow (iso.arc a) = flow a := by simp only [transportFlow, Equiv.symm_apply_apply]

@[simp] theorem transportFlow_symm {R : Type*} (flow : B → R) :
    iso.transportFlow (iso.symm.transportFlow flow) = flow := by
  funext b
  simp only [transportFlow, symm, Equiv.symm_symm, Equiv.apply_symm_apply]

variable [Fintype V] [Fintype A] [Fintype W] [Fintype B]

theorem balance_transport (flow : A → ℝ) (v : V) :
    K.balance (iso.transportFlow flow) (iso.vertex v) = N.balance flow v := by
  classical
  symm
  unfold FiniteNetwork.balance
  apply Fintype.sum_equiv iso.arc
  intro a
  simp only [iso.tail, iso.head, Equiv.apply_eq_iff_eq, transportFlow_arc]

theorem objective_transport (flow : A → ℝ) :
    K.objective (iso.transportFlow flow) = N.objective flow := by
  symm
  unfold FiniteNetwork.objective
  apply Fintype.sum_equiv iso.arc
  intro a
  simp only [iso.cost, transportFlow_arc]

theorem feasible_transport {flow : A → ℝ} (feasible : N.Feasible flow) :
    K.Feasible (iso.transportFlow flow) := by
  constructor
  · intro w
    obtain ⟨v, rfl⟩ := iso.vertex.surjective w
    rw [balance_transport, iso.demand]
    exact feasible.1 v
  · intro b
    obtain ⟨a, rfl⟩ := iso.arc.surjective b
    simpa only [iso.lower, iso.upper, transportFlow_arc] using feasible.2 a

theorem optimal_transport {flow : A → ℝ} (optimal : N.Optimal flow) :
    K.Optimal (iso.transportFlow flow) := by
  refine ⟨iso.feasible_transport optimal.1, ?_⟩
  intro other feasible
  have comparison := optimal.2 (iso.symm.transportFlow other) (iso.symm.feasible_transport feasible)
  rw [iso.objective_transport]
  simpa only [iso.symm.objective_transport] using comparison

/-- The first selected integral array is reinterpreted, without a second
minimum-cost-flow selection. -/
def transportResult (result : N.IntegralFlowResult) : K.IntegralFlowResult where
  flow := iso.transportFlow result.flow
  optimal := iso.optimal_transport result.optimal

@[simp] theorem transportResult_flow (result : N.IntegralFlowResult) (a : A) :
    (iso.transportResult result).flow (iso.arc a) = result.flow a := iso.transportFlow_arc _ _

def perturbed (U : ℕ) : Iso (N.perturbed U) (K.perturbed U) where
  vertex := iso.vertex
  arc := iso.arc
  tail := iso.tail
  head := iso.head
  lower := iso.lower
  upper := iso.upper
  cost := fun a => by
    simp only [FiniteNetwork.perturbed, FiniteNetwork.perturbationScale, iso.cost,
      Fintype.card_congr iso.arc]
  demand := iso.demand

def pullPotential (potential : W → ℤ) : V → ℤ := fun v => potential (iso.vertex v)

theorem pull_forward (flow : A → ℝ) (potential : W → ℤ)
    (forward : ∀ b, iso.transportFlow flow b < (K.upper b : ℝ) →
      potential (K.tail b) - potential (K.head b) ≤ K.cost b) :
    ∀ a, flow a < (N.upper a : ℝ) →
      iso.pullPotential potential (N.tail a) - iso.pullPotential potential (N.head a) ≤ N.cost a := by
  intro a slack
  have comparison := forward (iso.arc a) (by simpa only [transportFlow_arc, iso.upper] using slack)
  simpa only [iso.tail, iso.head, iso.cost, pullPotential] using comparison

theorem pull_reverse (flow : A → ℝ) (potential : W → ℤ)
    (reverse : ∀ b, (K.lower b : ℝ) < iso.transportFlow flow b →
      K.cost b ≤ potential (K.tail b) - potential (K.head b)) :
    ∀ a, (N.lower a : ℝ) < flow a →
      N.cost a ≤ iso.pullPotential potential (N.tail a) - iso.pullPotential potential (N.head a) := by
  intro a used
  have comparison := reverse (iso.arc a) (by simpa only [iso.lower, transportFlow_arc] using used)
  simpa only [iso.cost, iso.tail, iso.head, pullPotential] using comparison

end Iso

end BuyAtBulkTight.Solver.ExecutableNetworkIsomorphism

#print axioms BuyAtBulkTight.Solver.ExecutableNetworkIsomorphism.Iso.optimal_transport
#print axioms BuyAtBulkTight.Solver.ExecutableNetworkIsomorphism.Iso.transportResult
#print axioms BuyAtBulkTight.Solver.ExecutableNetworkIsomorphism.Iso.pull_forward
