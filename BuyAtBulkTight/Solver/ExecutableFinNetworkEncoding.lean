import BuyAtBulkTight.Solver.OneRequestExecutionMethod
import BuyAtBulkTight.Solver.ExecutableNetworkEncoding

set_option autoImplicit false

/-!
# Direct encoding for an already numbered finite network

For vertices `Fin n` and arcs `Fin m`, this encoding writes the input records
in their natural index order. It uses no chosen `Fintype.equivFin` permutation.
The only arc conversion is `Fin.cast` along the proved list-length equality,
which preserves the numeric index definitionally. Feasibility and optimality
are preserved against all real flows, and successful output words decode into
that same native arc order.

This is the representation bridge for the constructed auxiliary recovery
network. Constructing its records on the machine remains a separately costed
operation; these equivalence proofs do not charge that operation implicitly.
-/

namespace BuyAtBulkTight.Solver.ExecutableFinNetworkEncoding

open MinCostFlow
open scoped BigOperators

variable {n m : ℕ} (N : FiniteNetwork (Fin n) (Fin m))

def edgeData (e : Fin m) : Edge where
  tail := N.tail e
  head := N.head e
  lower := N.lower e
  upper := N.upper e
  cost := N.cost e

/-- Concrete ordered vertex and arc records, independent of any chosen
equivalence of a finite type with its cardinality. -/
def toInstance : Instance where
  n := n
  edges := List.ofFn (edgeData N)
  demand := List.ofFn N.demand

@[simp] theorem toInstance_n : (toInstance N).n = n := rfl

@[simp] theorem toInstance_m : (toInstance N).m = m := by
  simp only [toInstance, Instance.m, List.length_ofFn]

def arcEquiv : Fin m ≃ Fin (toInstance N).m := finCongr (toInstance_m N).symm

@[simp] theorem arcEquiv_val (e : Fin m) : (arcEquiv N e).val = e.val := rfl

@[simp] theorem arcEquiv_symm_val (e : Fin (toInstance N).m) :
    ((arcEquiv N).symm e).val = e.val := rfl

@[simp] theorem edge_arcEquiv (e : Fin m) :
    (toInstance N).edge (arcEquiv N e) = edgeData N e := by
  simp only [Instance.edge, toInstance, List.getElem_ofFn]
  rfl

@[simp] theorem demand_eq (v : Fin n) : (toInstance N).d v.val = N.demand v := by
  unfold Instance.d
  rw [List.getD_eq_getElem _ _ (by simpa only [toInstance, List.length_ofFn] using v.isLt)]
  simp only [toInstance, List.getElem_ofFn]

theorem valid : (toInstance N).IsValid := by
  constructor
  · intro edge member
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
    exact ⟨(N.tail e).isLt, (N.head e).isLt⟩
  · exact List.length_ofFn

def encodeFlow {K : Type*} (flow : Fin m → K) : Fin (toInstance N).m → K :=
  fun e => flow ((arcEquiv N).symm e)

def decodeFlow {K : Type*} (flow : Fin (toInstance N).m → K) : Fin m → K :=
  fun e => flow (arcEquiv N e)

@[simp] theorem encodeFlow_arcEquiv {K : Type*} (flow : Fin m → K) (e : Fin m) :
    encodeFlow N flow (arcEquiv N e) = flow e := by simp [encodeFlow]

@[simp] theorem decode_encode {K : Type*} (flow : Fin m → K) :
    decodeFlow N (encodeFlow N flow) = flow := by funext e; simp [decodeFlow]

@[simp] theorem encode_decode {K : Type*} (flow : Fin (toInstance N).m → K) :
    encodeFlow N (decodeFlow N flow) = flow := by funext e; simp [encodeFlow, decodeFlow]

noncomputable section

theorem incidence (e : Fin m) (v : Fin n) :
    ((toInstance N).edge (arcEquiv N e)).b v.val =
      (if v = N.tail e then (1 : ℝ) else 0) - (if v = N.head e then 1 else 0) := by
  rw [edge_arcEquiv]
  simp only [Edge.b, edgeData, Fin.val_inj]

theorem encoded_balance (flow : Fin m → ℝ) (v : Fin n) :
    (∑ e, ((toInstance N).edge e).b v.val * encodeFlow N flow e) = N.balance flow v := by
  symm
  unfold FiniteNetwork.balance
  apply Fintype.sum_equiv (arcEquiv N)
  intro e
  simp only [incidence, encodeFlow_arcEquiv]
  by_cases tail : v = N.tail e <;> by_cases head : v = N.head e <;> simp [tail, head]

theorem encoded_objective (flow : Fin m → ℝ) :
    (toInstance N).cost (encodeFlow N flow) = N.objective flow := by
  symm
  unfold FiniteNetwork.objective Instance.cost
  apply Fintype.sum_equiv (arcEquiv N)
  intro e
  simp only [edge_arcEquiv, encodeFlow_arcEquiv, edgeData]

theorem encoded_feasible_iff (flow : Fin m → ℝ) :
    (toInstance N).IsFeasible (encodeFlow N flow) ↔ N.Feasible flow := by
  constructor
  · intro feasible
    constructor
    · intro v
      calc
        N.balance flow v = ∑ e, ((toInstance N).edge e).b v.val * encodeFlow N flow e :=
          (encoded_balance N flow v).symm
        _ = ((toInstance N).d v.val : ℝ) := feasible.1 v
        _ = _ := by rw [demand_eq]
    · intro e
      simpa only [edge_arcEquiv, encodeFlow_arcEquiv, edgeData] using feasible.2 (arcEquiv N e)
  · intro feasible
    constructor
    · intro v
      change Fin n at v
      calc
        _ = N.balance flow v := encoded_balance N flow v
        _ = (N.demand v : ℝ) := feasible.1 v
        _ = _ := congrArg (fun z : ℤ => (z : ℝ)) (demand_eq N v).symm
    · intro e
      obtain ⟨e, rfl⟩ := (arcEquiv N).surjective e
      simpa only [edge_arcEquiv, encodeFlow_arcEquiv, edgeData] using feasible.2 e

theorem encoded_optimal_iff (flow : Fin m → ℝ) :
    (toInstance N).IsMinCostFlow (encodeFlow N flow) ↔ N.Optimal flow := by
  constructor
  · intro optimal
    refine ⟨(encoded_feasible_iff N flow).mp optimal.1, ?_⟩
    intro other feasible
    have bound := optimal.2 (encodeFlow N other) ((encoded_feasible_iff N other).mpr feasible)
    simpa only [encoded_objective] using bound
  · intro optimal
    refine ⟨(encoded_feasible_iff N flow).mpr optimal.1, ?_⟩
    intro other feasible
    have feasible' : N.Feasible (decodeFlow N other) := by
      apply (encoded_feasible_iff N _).mp
      simpa only [encode_decode] using feasible
    have bound := optimal.2 (decodeFlow N other) feasible'
    rw [← encoded_objective N flow, ← encoded_objective N (decodeFlow N other), encode_decode] at bound
    exact bound

/-- The mathematical decoder uses exactly the numeric index of each native
arc, rather than a chosen permutation. -/
def decodedFlow (output : List ℕ) : Fin m → ℤ :=
  decodeFlow N ((ExecutableNetworkEncoding.decodeAnswer (toInstance N) output).getD (fun _ => 0))

theorem decodedFlow_encoding (feasible : ∃ flow, N.Feasible flow)
    (output : List ℕ) (correct : (toInstance N).IsCorrectAnswer output) :
    output = 1 :: (List.finRange (toInstance N).m).flatMap
      (fun e => encodeInt (toInstance N).limbWidth (encodeFlow N (decodedFlow N output) e)) := by
  rcases correct with ⟨_, impossible⟩ | ⟨flow, _, rfl⟩
  · obtain ⟨flow, feasible⟩ := feasible
    exact (impossible (encodeFlow N flow) ((encoded_feasible_iff N flow).mpr feasible)).elim
  · simp only [decodedFlow, ExecutableNetworkEncoding.decodeAnswer_encoded,
      Option.getD_some, encode_decode]

theorem decodedFlow_optimal (feasible : ∃ flow, N.Feasible flow)
    (output : List ℕ) (correct : (toInstance N).IsCorrectAnswer output) :
    N.Optimal (fun e => (decodedFlow N output e : ℝ)) := by
  rcases correct with ⟨_, impossible⟩ | ⟨flow, optimal, rfl⟩
  · obtain ⟨flow, feasible⟩ := feasible
    exact (impossible (encodeFlow N flow) ((encoded_feasible_iff N flow).mpr feasible)).elim
  · apply (encoded_optimal_iff N _).mp
    simp only [decodedFlow, ExecutableNetworkEncoding.decodeAnswer_encoded, Option.getD_some]
    change (toInstance N).IsMinCostFlow
      (fun e => (flow (arcEquiv N ((arcEquiv N).symm e)) : ℝ))
    simpa only [Equiv.apply_symm_apply] using optimal

theorem decodedFlow_index (output : List ℕ) (e : Fin m) :
    decodedFlow N output e =
      ((ExecutableNetworkEncoding.decodeAnswer (toInstance N) output).getD
        (fun _ => 0)) ⟨e.val, by rw [toInstance_m]; exact e.isLt⟩ := rfl

end

end BuyAtBulkTight.Solver.ExecutableFinNetworkEncoding

#print axioms BuyAtBulkTight.Solver.ExecutableFinNetworkEncoding.decodedFlow_optimal
