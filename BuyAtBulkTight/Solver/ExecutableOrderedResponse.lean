import BuyAtBulkTight.Solver.ExecutableOrderedSplitLayout
import BuyAtBulkTight.Solver.ExecutableTwoCallPrices

set_option autoImplicit false

/-!
# Correctness of the one physically ordered two-call response

The first result is decoded from the solver execution on the explicitly
ordered split graph. Its actual arc array is interpreted in the abstract
split network by `canonicalIso`; there is no second execution on another
numbering. The second result belongs to the residual recovery network of
that same first array. Its actual label traversal is pulled back along the
vertex interpretation. The path decoder is used only by the refinement
proofs, not by any machine procedure in this module.

The fixed solver parameter carries proved executions. Instantiating it
with the closed upstream program and composing the preceding physical
input construction are separate obligations; this module makes no claim
that an arbitrary optimum selection has an implementation or a runtime.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedResponse

open Sequential Sequential.OneRequestExecution ExecutableSplitNumbering
open scoped BigOperators

variable {n d : ℕ} (G : SimpleGraph (Fin n)) (dartOrder : G.Dart ≃ Fin d)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

/-- Mathematical interpretation of one already retained, ordered request.
The stored scalar and endpoint arrays are constructed by the separate
checked input writers. -/
structure Request where
  M : ℕ
  positive : 0 < M
  opening : Fin n → ℝ
  nonnegative : ∀ v, 0 ≤ opening v
  grid : ∀ v, OnGrid M (opening v)
  cap : ∀ v, opening v ≤ 2
  buying : Fin n → ℤ
  rental : Fin n → ℤ
  buying_nonnegative : ∀ v, 0 ≤ buying v
  rental_nonnegative : ∀ v, 0 ≤ rental v
  source : Fin n
  target : Fin n
  path : G.Path source target

namespace Request

variable {G dartOrder} (input : Request G)

def original := splitNetwork G input.M input.opening input.buying input.rental input.source input.target

def network (dartOrder : G.Dart ≃ Fin d) :=
  canonicalModel G dartOrder input.M input.opening input.buying input.rental input.source input.target

def iso (dartOrder : G.Dart ≃ Fin d) : ExecutableNetworkIsomorphism.Iso input.original (input.network dartOrder) :=
  canonicalIso G dartOrder input.M input.opening input.buying input.rental input.source input.target

theorem feasible (dartOrder : G.Dart ≃ Fin d) : ∃ f, (input.network dartOrder).Feasible f :=
  ⟨_, (input.iso dartOrder).feasible_transport
    (liftedFlow_feasible G input.positive input.opening input.nonnegative input.grid input.buying input.rental
      (UnitFlow.dirac input.path))⟩

theorem zero_lower (dartOrder : G.Dart ≃ Fin d) : ∀ a, (input.network dartOrder).lower a = 0 := by
  intro a
  obtain ⟨b, rfl⟩ := (input.iso dartOrder).arc.surjective a
  rw [(input.iso dartOrder).lower]
  rfl

theorem upper_bound (dartOrder : G.Dart ≃ Fin d) :
    ∀ a, (input.network dartOrder).upper a ≤ (2 * input.M : ℕ) := by
  intro a
  obtain ⟨b, rfl⟩ := (input.iso dartOrder).arc.surjective a
  rw [(input.iso dartOrder).upper]
  simpa only [original, splitNetwork, Nat.cast_mul, Nat.cast_ofNat] using
    (splitCapacity_bounds_for_perturbation G input.positive input.opening input.grid input.cap b).2

end Request

variable {G} (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance : Nonempty (G.Path input.source input.target) := ⟨input.path⟩

/-- The actual first machine result in the exact physical input model. -/
def first := ExecutableFirstResult.result (input.network dartOrder) (2 * input.M) solver coins
  (input.feasible dartOrder)

/-- Reinterpret that one returned vector on the abstract split arcs. -/
def decodedFirst : (input.original.perturbed (2 * input.M)).IntegralFlowResult :=
  ((input.iso dartOrder).perturbed (2 * input.M)).symm.transportResult (first dartOrder input solver coins)

@[simp] theorem decodedFirst_flow (a : SplitArc G) :
    (decodedFirst dartOrder input solver coins).flow a =
      (first dartOrder input solver coins).flow ((input.iso dartOrder).arc a) := rfl

theorem first_original_optimal :
    (input.network dartOrder).Optimal (fun a => ((first dartOrder input solver coins).flow a : ℝ)) :=
  (input.network dartOrder).original_optimal_of_perturbed (2 * input.M)
    (input.zero_lower dartOrder) (input.upper_bound dartOrder) _
    (first dartOrder input solver coins).optimal

/-- The exact second returned vector used by the machine's label traversal. -/
def second := ExecutableRecoveredArrayLabels.routingResult solver coins (input.network dartOrder)
  (fun a => ((first dartOrder input solver coins).flow a : ℝ))

def labels := ExecutableResidualPrices.labels (input.network dartOrder)
  (first dartOrder input solver coins).flow solver coins

def potential (v : SplitVertex (Fin n)) : ℤ :=
  labels dartOrder input solver coins
    ((input.network dartOrder).vertexEquiv ((input.iso dartOrder).vertex v))

theorem potential_eq_recovered (v : SplitVertex (Fin n)) :
    potential dartOrder input solver coins v =
      (input.network dartOrder).recoveredPotential
        (fun a => ((first dartOrder input solver coins).flow a : ℝ))
        (second dartOrder input solver coins).flow ((input.iso dartOrder).vertex v) := by
  simp only [potential, labels, ExecutableResidualPrices.labels, Equiv.symm_apply_apply, second]

def recovery := (input.network dartOrder).recoveryOfIntegralResult
  (fun a => ((first dartOrder input solver coins).flow a : ℝ))
  (first_original_optimal dartOrder input solver coins) (second dartOrder input solver coins)

theorem forward (a : SplitArc G)
    (active : ((decodedFirst dartOrder input solver coins).flow a : ℝ) <
      (splitCapacity G input.M input.opening a : ℝ)) :
    potential dartOrder input solver coins (splitTail G a) -
      potential dartOrder input solver coins (splitHead G a) ≤ splitCost G input.buying input.rental a := by
  have actual := (recovery dartOrder input solver coins).forward ((input.iso dartOrder).arc a)
  have use : ((first dartOrder input solver coins).flow ((input.iso dartOrder).arc a) : ℝ) <
      ((input.network dartOrder).upper ((input.iso dartOrder).arc a) : ℝ) := by
    simpa only [decodedFirst_flow, (input.iso dartOrder).upper, Request.original, splitNetwork] using active
  have inequality := actual use
  simpa only [recovery, FiniteNetwork.recoveryOfIntegralResult_routing,
    (input.iso dartOrder).tail, (input.iso dartOrder).head, (input.iso dartOrder).cost,
    Request.original, splitNetwork, ← potential_eq_recovered] using inequality

theorem reverse (a : SplitArc G)
    (active : (0 : ℝ) < (decodedFirst dartOrder input solver coins).flow a) :
    splitCost G input.buying input.rental a ≤
      potential dartOrder input solver coins (splitTail G a) -
        potential dartOrder input solver coins (splitHead G a) := by
  have actual := (recovery dartOrder input solver coins).reverse ((input.iso dartOrder).arc a)
  have use : ((input.network dartOrder).lower ((input.iso dartOrder).arc a) : ℝ) <
      ((first dartOrder input solver coins).flow ((input.iso dartOrder).arc a) : ℝ) := by
    simpa only [decodedFirst_flow, input.zero_lower dartOrder, Int.cast_zero] using active
  have inequality := actual use
  simpa only [recovery, FiniteNetwork.recoveryOfIntegralResult_routing,
    (input.iso dartOrder).tail, (input.iso dartOrder).head, (input.iso dartOrder).cost,
    Request.original, splitNetwork, ← potential_eq_recovered] using inequality

/-- Designated proof-side decoding of the same first arc array. -/
def pathFlow : UnitFlow (G.Path input.source input.target) :=
  decodedPaths G input.positive input.opening input.buying input.rental
    (decodedFirst dartOrder input solver coins).flow (decodedFirst dartOrder input solver coins).optimal.1

theorem pathFlow_spec :
    (∀ p, OnGrid input.M ((pathFlow dartOrder input solver coins).mass p)) ∧
    (Finset.univ.filter fun p => (pathFlow dartOrder input solver coins).mass p ≠ 0).card ≤
      Fintype.card G.Dart + 1 ∧
    (∀ u v, (pathFlow dartOrder input solver coins).transport G u v ≤
      (projectedTransport G input.M (decodedFirst dartOrder input solver coins).flow u v : ℝ)) ∧
    ∀ v, (pathFlow dartOrder input solver coins).nodeLoad G v ≤
      (projectedNode G input.M (decodedFirst dartOrder input solver coins).flow v : ℝ) :=
  decodedPaths_spec G input.positive input.opening input.buying input.rental
    (decodedFirst dartOrder input solver coins).flow (decodedFirst dartOrder input solver coins).optimal.1

theorem projection_exact :
    (∀ v, (input.M : ℝ) * (pathFlow dartOrder input solver coins).nodeLoad G v =
      ((decodedFirst dartOrder input solver coins).flow (.inl (v, false)) : ℝ) +
        ((decodedFirst dartOrder input solver coins).flow (.inl (v, true)) : ℝ)) ∧
    ∀ dart : G.Dart, (input.M : ℝ) * (pathFlow dartOrder input solver coins).transport G dart.fst dart.snd =
      ((decodedFirst dartOrder input solver coins).flow (.inr dart) : ℝ) :=
  perturbed_projection_exact G input.positive input.opening input.nonnegative input.grid
    input.buying input.rental input.buying_nonnegative input.rental_nonnegative
    (decodedFirst dartOrder input solver coins).flow (decodedFirst dartOrder input solver coins).optimal
    (pathFlow dartOrder input solver coins) (pathFlow_spec dartOrder input solver coins).2.2.1
    (pathFlow_spec dartOrder input solver coins).2.2.2

theorem arc_bound (a : SplitArc G) :
    0 ≤ (decodedFirst dartOrder input solver coins).flow a ∧
      (decodedFirst dartOrder input solver coins).flow a ≤ (input.M : ℤ) :=
  raw_arc_le_required G input.positive input.opening input.buying input.rental
    (decodedFirst dartOrder input solver coins).flow (decodedFirst dartOrder input solver coins).optimal.1
    (pathFlow dartOrder input solver coins) (projection_exact dartOrder input solver coins).1
    (projection_exact dartOrder input solver coins).2 a

/-- Exact primal/dual equality for the transported first array and the
actual traversal of its second machine result. -/
theorem raw_identity :
    (∀ v, 0 ≤ splitPrice input.rental (potential dartOrder input solver coins) v ∧
      splitPrice input.rental (potential dartOrder input solver coins) v ≤ (input.buying v : ℝ)) ∧
    graphExcessCost G input.buying input.rental input.opening (pathFlow dartOrder input solver coins) =
      graphDistance G input.source input.target
        (fun v => (input.rental v : ℝ) + splitPrice input.rental (potential dartOrder input solver coins) v) -
        ∑ v, splitPrice input.rental (potential dartOrder input solver coins) v * input.opening v := by
  have bound : ∀ a, ((decodedFirst dartOrder input solver coins).flow a : ℝ) ≤ input.M := by
    intro a
    exact_mod_cast (arc_bound dartOrder input solver coins a).2
  exact graph_excess_of_raw_potential G input.positive input.opening input.nonnegative input.grid
    input.buying input.rental input.buying_nonnegative
    (decodedFirst dartOrder input solver coins).flow (decodedFirst dartOrder input solver coins).optimal.1
    (pathFlow dartOrder input solver coins) (projection_exact dartOrder input solver coins).1
    (projection_exact dartOrder input solver coins).2 bound (potential dartOrder input solver coins)
    (forward dartOrder input solver coins) (reverse dartOrder input solver coins)

end BuyAtBulkTight.Solver.ExecutableOrderedResponse

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.decodedFirst_flow
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.raw_identity
