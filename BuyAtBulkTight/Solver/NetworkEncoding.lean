import BuyAtBulkTight.External.MinCostFlow.IPM.IntegralOptimum
import BuyAtBulkTight.External.MinCostFlow.RealOptimalPotential
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

set_option autoImplicit false

/-!
A lossless finite-type encoding of the integer-capacitated minimum-cost-flow
problem. Parallel arcs and loops retain their original arc identities. The
optimal flow below is compared against every real feasible flow; integrality
and residual potentials are consequences of the imported, proved flow theorems.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace BuyAtBulkTight.Solver
open scoped BigOperators

/-- A finite directed network with integer data and individually identified arcs. -/
structure FiniteNetwork (V A : Type*) where
  tail : A → V
  head : A → V
  lower : A → ℤ
  upper : A → ℤ
  cost : A → ℤ
  demand : V → ℤ

namespace FiniteNetwork
variable {V A : Type*} [Fintype V] [Fintype A]
variable (N : FiniteNetwork V A)

def balance (f : A → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ a, ((if v = N.tail a then (1 : ℝ) else 0) -
    (if v = N.head a then 1 else 0)) * f a

def Feasible (f : A → ℝ) : Prop :=
  (∀ v, N.balance f v = (N.demand v : ℝ)) ∧
  ∀ a, (N.lower a : ℝ) ≤ f a ∧ f a ≤ (N.upper a : ℝ)

def objective (f : A → ℝ) : ℝ := ∑ a, (N.cost a : ℝ) * f a

def Optimal (f : A → ℝ) : Prop :=
  N.Feasible f ∧ ∀ g, N.Feasible g → N.objective f ≤ N.objective g

def edgeData (a : A) : MinCostFlow.Edge where
  tail := (Fintype.equivFin V (N.tail a)).val
  head := (Fintype.equivFin V (N.head a)).val
  lower := N.lower a
  upper := N.upper a
  cost := N.cost a

def toInstance : MinCostFlow.Instance where
  n := Fintype.card V
  edges := List.ofFn (fun j : Fin (Fintype.card A) =>
    N.edgeData ((Fintype.equivFin A).symm j))
  demand := List.ofFn (fun v : Fin (Fintype.card V) =>
    N.demand ((Fintype.equivFin V).symm v))

@[simp] theorem toInstance_n : N.toInstance.n = Fintype.card V := rfl

@[simp] theorem toInstance_m : N.toInstance.m = Fintype.card A := by
  simp [toInstance, MinCostFlow.Instance.m]

def vertexEquiv : V ≃ Fin N.toInstance.n := Fintype.equivFin V

def arcEquiv : A ≃ Fin N.toInstance.m :=
  (Fintype.equivFin A).trans (finCongr N.toInstance_m.symm)

@[simp] theorem vertexEquiv_val (v : V) :
    (N.vertexEquiv v).val = (Fintype.equivFin V v).val := rfl

@[simp] theorem arcEquiv_val (a : A) :
    (N.arcEquiv a).val = (Fintype.equivFin A a).val := rfl

@[simp] theorem edge_arcEquiv (a : A) :
    N.toInstance.edge (N.arcEquiv a) = N.edgeData a := by
  simp only [MinCostFlow.Instance.edge, toInstance, List.getElem_ofFn]
  change N.edgeData ((Fintype.equivFin A).symm (Fintype.equivFin A a)) = _
  simp

@[simp] theorem demand_vertexEquiv (v : V) :
    N.toInstance.d (N.vertexEquiv v).val = N.demand v := by
  unfold MinCostFlow.Instance.d
  rw [List.getD_eq_getElem _ _ (by simpa [toInstance] using (N.vertexEquiv v).isLt)]
  simp only [toInstance, List.getElem_ofFn]
  exact congrArg N.demand ((Fintype.equivFin V).symm_apply_apply v)

@[simp] theorem incidence_arc_vertex (a : A) (v : V) :
    (N.toInstance.edge (N.arcEquiv a)).b (N.vertexEquiv v).val =
      (if v = N.tail a then (1 : ℝ) else 0) -
      (if v = N.head a then 1 else 0) := by
  classical
  rw [edge_arcEquiv]
  have eqv (x y : V) :
      (Fintype.equivFin V x).val = (Fintype.equivFin V y).val ↔ x = y := by
    constructor
    · intro h
      exact (Fintype.equivFin V).injective (Fin.ext h)
    · rintro rfl
      rfl
  simp only [MinCostFlow.Edge.b, edgeData, vertexEquiv_val, eqv]

theorem toInstance_valid : N.toInstance.IsValid := by
  constructor
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨(Fintype.equivFin V (N.tail ((Fintype.equivFin A).symm j))).isLt,
      (Fintype.equivFin V (N.head ((Fintype.equivFin A).symm j))).isLt⟩
  · simp [toInstance]

def encodeFlow {K : Type*} (f : A → K) : Fin N.toInstance.m → K :=
  fun j => f (N.arcEquiv.symm j)

def decodeFlow {K : Type*} (f : Fin N.toInstance.m → K) : A → K :=
  fun a => f (N.arcEquiv a)

@[simp] theorem encodeFlow_arcEquiv {K : Type*} (f : A → K) (a : A) :
    N.encodeFlow f (N.arcEquiv a) = f a := by simp [encodeFlow]

@[simp] theorem decode_encode {K : Type*} (f : A → K) :
    N.decodeFlow (N.encodeFlow f) = f := by funext a; simp [decodeFlow]

@[simp] theorem encode_decode {K : Type*} (f : Fin N.toInstance.m → K) :
    N.encodeFlow (N.decodeFlow f) = f := by funext j; simp [encodeFlow, decodeFlow]

/-- The encoded incidence equation is exactly the typed balance equation. -/
theorem encoded_balance (f : A → ℝ) (v : V) :
    (∑ j, (N.toInstance.edge j).b (N.vertexEquiv v).val * N.encodeFlow f j) =
      N.balance f v := by
  symm
  unfold balance
  apply Fintype.sum_equiv N.arcEquiv
  intro a
  simp only [incidence_arc_vertex, encodeFlow_arcEquiv]

@[simp] theorem encoded_objective (f : A → ℝ) :
    N.toInstance.cost (N.encodeFlow f) = N.objective f := by
  symm
  unfold objective MinCostFlow.Instance.cost
  apply Fintype.sum_equiv N.arcEquiv
  intro a
  simp [edgeData]

theorem encoded_feasible_iff (f : A → ℝ) :
    N.toInstance.IsFeasible (N.encodeFlow f) ↔ N.Feasible f := by
  constructor
  · intro hf
    constructor
    · intro v
      have h := hf.1 (N.vertexEquiv v)
      simpa only [encoded_balance, demand_vertexEquiv] using h
    · intro a
      have h := hf.2 (N.arcEquiv a)
      simpa [edgeData] using h
  · intro hf
    constructor
    · intro v
      obtain ⟨v, rfl⟩ := N.vertexEquiv.surjective v
      rw [encoded_balance, demand_vertexEquiv]
      exact hf.1 v
    · intro a
      obtain ⟨a, rfl⟩ := N.arcEquiv.surjective a
      simpa [edgeData] using hf.2 a

theorem encoded_optimal_iff (f : A → ℝ) :
    N.toInstance.IsMinCostFlow (N.encodeFlow f) ↔ N.Optimal f := by
  constructor
  · intro hf
    refine ⟨(N.encoded_feasible_iff f).mp hf.1, ?_⟩
    intro g hg
    have h := hf.2 (N.encodeFlow g) ((N.encoded_feasible_iff g).mpr hg)
    simpa only [encoded_objective] using h
  · intro hf
    refine ⟨(N.encoded_feasible_iff f).mpr hf.1, ?_⟩
    intro g hg
    have hfeas : N.Feasible (N.decodeFlow g) := by
      apply (N.encoded_feasible_iff _).mp
      simpa using hg
    have h := hf.2 (N.decodeFlow g) hfeas
    rw [← N.encoded_objective f, ← N.encoded_objective (N.decodeFlow g)] at h
    simpa using h

/-- Integer input data admit an integral optimum whenever the real feasible set
is nonempty. The comparison includes all real feasible competitors. -/
theorem exists_integral_optimum (seed : ∃ f : A → ℝ, N.Feasible f) :
    ∃ f : A → ℤ, N.Optimal (fun a => (f a : ℝ)) := by
  obtain ⟨f, hf⟩ := seed
  have encodedSeed : ∃ g, N.toInstance.IsFeasible g :=
    ⟨N.encodeFlow f, (N.encoded_feasible_iff f).mpr hf⟩
  obtain ⟨g, optimal, integral⟩ :=
    MinCostFlow.IPM.exists_integral_minCostFlow N.toInstance N.toInstance_valid encodedSeed
  choose z hz using integral
  let result : A → ℤ := fun a => z (N.arcEquiv a)
  have result_eq : N.encodeFlow (fun a => (result a : ℝ)) = g := by
    funext j
    simp only [encodeFlow, result, Equiv.apply_symm_apply]
    exact (hz j).symm
  refine ⟨result, (N.encoded_optimal_iff _).mp ?_⟩
  rw [result_eq]
  exact optimal

/-- Every real optimum has integral vertex potentials satisfying the exact
forward and reverse residual inequalities. -/
theorem exists_optimal_potential (f : A → ℝ) (hf : N.Optimal f) :
    ∃ y : V → ℤ,
      (∀ a, f a < (N.upper a : ℝ) →
        y (N.tail a) - y (N.head a) ≤ N.cost a) ∧
      (∀ a, (N.lower a : ℝ) < f a →
        N.cost a ≤ y (N.tail a) - y (N.head a)) := by
  obtain ⟨y, forward, reverse⟩ :=
    BuyAtBulkTight.MCF.exists_optimal_real_potential N.toInstance N.toInstance_valid
      (N.encodeFlow f) ((N.encoded_optimal_iff f).mpr hf)
  refine ⟨fun v => y (Fintype.equivFin V v).val, ?_, ?_⟩
  · intro a ha
    have active : N.encodeFlow f (N.arcEquiv a) <
        (N.toInstance.edge (N.arcEquiv a)).upper := by
      simpa [edgeData] using ha
    simpa only [edge_arcEquiv, edgeData] using forward (N.arcEquiv a) active
  · intro a ha
    have active : ((N.toInstance.edge (N.arcEquiv a)).lower : ℝ) <
        N.encodeFlow f (N.arcEquiv a) := by
      simpa [edgeData] using ha
    simpa only [edge_arcEquiv, edgeData] using reverse (N.arcEquiv a) active

end FiniteNetwork
end BuyAtBulkTight.Solver
