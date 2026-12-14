import BuyAtBulkTight.Solver.ExecutablePreparedRequest
import BuyAtBulkTight.Solver.ExecutableOrderedPrices

set_option autoImplicit false

/-!
# The ordered split producer and both MCF calls in one program

The initial memory contains retained vertex triples and explicitly ordered
directed endpoints. The program builds the split graph and its queries,
constructs the canonical perturbed input, runs both actual MCF calls, and
returns the complete masked price array. All stages use one memory. The
intermediate-memory witness in the contract is the state returned by the
actual producer call; it does not select a flow, potential, or new solver
execution.
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace BuyAtBulkTight.Solver.ExecutableOrderedRequest

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine
open Sequential ExecutableOrderedResponse ExecutableOrderedSplitLayout

/-- Arguments `[coefficients, n, directedArcs, d, source, target, M, heap]`.
The source/target arguments use the original input vertex numbers. -/
def body (split prepare : ℕ) : Stmt :=
  .call 8 split [.reg 0, .reg 1, .reg 2, .reg 3, .reg 6, .reg 7] ;;
  .assign 9 (.bin .add (.bin .mul (.const 2) (.reg 1)) (.reg 3)) ;;
  .assign 10 (.bin .add (.bin .add (.reg 7) (.const 2)) (.bin .mul (.const 5) (.reg 9))) ;;
  .call 11 prepare [.reg 7, .reg 10, .reg 1, .bin .mul (.const 2) (.reg 4),
    .bin .add (.bin .mul (.const 2) (.reg 5)) (.const 1), .reg 6,
    .bin .mul (.const 2) (.reg 6), .reg 8] ;;
  .ret (.reg 11)

def prepareBase (b : ℕ) : ℕ := b + 1 + (ExecutableOrderedSplitInput.module (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (prepareBase b) ::
    (ExecutableOrderedSplitInput.module (b + 1) ++ ExecutablePreparedRequest.module solver (prepareBase b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

def splitEnd (n d heap : ℕ) : ℕ := heap + 2 + 14 * n + 5 * d
def queryStart (n d heap : ℕ) : ℕ := heap + 2 + 5 * (2 * n + d)

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

def sourceVertex := (input.iso dartOrder).vertex (input.source, false)
def targetVertex := (input.iso dartOrder).vertex (input.target, true)

theorem source_index : ((input.network dartOrder).vertexEquiv (sourceVertex dartOrder input)).val =
    2 * input.source.val := by
  change ((ExecutableSplitNumbering.canonicalModel G dartOrder input.M input.opening input.buying input.rental
    input.source input.target).vertexEquiv
      ((ExecutableSplitNumbering.canonicalIso G dartOrder input.M input.opening input.buying input.rental
        input.source input.target).vertex (input.source, false))).val = _
  erw [encoded_vertex]
  exact ExecutableSplitNumbering.vertexNumber_false _ _

theorem target_index : ((input.network dartOrder).vertexEquiv (targetVertex dartOrder input)).val =
    2 * input.target.val + 1 := by
  change ((ExecutableSplitNumbering.canonicalModel G dartOrder input.M input.opening input.buying input.rental
    input.source input.target).vertexEquiv
      ((ExecutableSplitNumbering.canonicalIso G dartOrder input.M input.opening input.buying input.rental
        input.source input.target).vertex (input.target, true))).val = _
  erw [encoded_vertex]
  exact ExecutableSplitNumbering.vertexNumber_true _ _

def preparedArgs (_coefficient heap : ℕ) : List ℕ :=
  [heap, queryStart n d heap, n, 2 * input.source.val, 2 * input.target.val + 1,
    input.M, 2 * input.M, splitEnd n d heap]

/-- Explicit scalar bounds for the actual first input and continuation.
All fields concern word magnitudes or allocated addresses. -/
structure Budget (w C coefficient heap : ℕ) : Prop where
  originalWords : ∀ value ∈ ExecutableFirstRecordBuilder.inputWords (input.network dartOrder).toInstance.n
    (ExecutableFirstInputLayout.originalArcs (input.network dartOrder)), value < 2 ^ w
  multiplierWord : ExecutableFirstRecordBuilder.multiplier (2 * input.M)
    (ExecutableFirstInputLayout.originalArcs (input.network dartOrder)) < 2 ^ w
  perturbationWords : ∀ arc ∈ ExecutableFirstInputLayout.originalArcs (input.network dartOrder),
    ExecutableFirstRecordBuilder.multiplier (2 * input.M)
      (ExecutableFirstInputLayout.originalArcs (input.network dartOrder)) * arc.cost.natAbs + 1 < 2 ^ w
  inputSpace : ExecutableFirstCanonicalInput.inputStart (input.network dartOrder) (2 * input.M) input.M
    (sourceVertex dartOrder input) (targetVertex dartOrder input) (splitEnd n d heap) +
      ((input.network dartOrder).perturbed (2 * input.M)).toInstance.encode.length < 2 ^ w
  bitWord : ((input.network dartOrder).perturbed (2 * input.M)).toInstance.bitLength < 2 ^ w
  baseWord : 2 ^ ((input.network dartOrder).perturbed (2 * input.M)).toInstance.limbWidth < 2 ^ w
  tokenWords : ∀ token ∈ ExecutableInputLayout.instanceTokens
    ((input.network dartOrder).perturbed (2 * input.M)).toInstance, token.value.natAbs < 2 ^ w
  continuation : ExecutableTwoCallBudget.Budget (input.network dartOrder) (2 * input.M) solver coins
    (input.feasible dartOrder) w C input.M (queries dartOrder input coefficient)
    (ExecutablePreparedRequest.inputEnd (input.network dartOrder) (2 * input.M) input.M
      (sourceVertex dartOrder input) (targetVertex dartOrder input) (splitEnd n d heap))

def contract (w C : ℕ) : Contract where
  pre args mem := ∃ coefficient directed heap,
    args = [coefficient, n, directed, d, input.source.val, input.target.val, input.M, heap] ∧
    (ExecutableOrderedSplitInput.contract w input.M
      (vertexRecords input.M input.opening input.buying input.rental) (dartRecords G dartOrder)).pre
        [coefficient, n, directed, d, input.M, heap] mem ∧
    Budget dartOrder input solver coins w C coefficient heap
  post args mem returned mem' := ∃ builtMemory,
    (∀ address < args.getD 7 0, builtMemory address = mem address) ∧
    (ExecutablePreparedRequest.contract (input.network dartOrder) (2 * input.M) input.M
      (sourceVertex dartOrder input) (targetVertex dartOrder input) solver coins (input.feasible dartOrder)
      w C (queries dartOrder input (args.getD 0 0))).post
        (preparedArgs (d := d) input (args.getD 0 0) (args.getD 7 0)) builtMemory returned mem'
  cost args _ := 500 * n + 180 * d + 250 +
    (ExecutablePreparedRequest.contract (input.network dartOrder) (2 * input.M) input.M
      (sourceVertex dartOrder input) (targetVertex dartOrder input) solver coins (input.feasible dartOrder)
      w C (queries dartOrder input (args.getD 0 0))).cost [] (fun _ => 0) + 200

theorem cost_nonnegative : ∀ a, 0 ≤ (input.network dartOrder).cost a := by
  intro a
  obtain ⟨original, rfl⟩ := (input.iso dartOrder).arc.surjective a
  rw [(input.iso dartOrder).cost]
  exact splitCost_nonnegative_for_perturbation G input.buying input.rental
    input.buying_nonnegative input.rental_nonnegative original

theorem original_costs_nonnegative :
    ∀ arc ∈ ExecutableFirstInputLayout.originalArcs (input.network dartOrder), 0 ≤ arc.cost := by
  intro arc member
  simp only [ExecutableFirstInputLayout.originalArcs, FiniteNetwork.toInstance, List.map_ofFn] at member
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
  exact cost_nonnegative dartOrder input _

theorem upper_nonnegative : ∀ a, 0 ≤ (input.network dartOrder).upper a := by
  intro a
  obtain ⟨original, rfl⟩ := (input.iso dartOrder).arc.surjective a
  rw [(input.iso dartOrder).upper]
  exact (splitCapacity_bounds_for_perturbation G input.positive input.opening input.grid input.cap original).1

theorem demands : ∀ v, (input.network dartOrder).demand v =
    if v = sourceVertex dartOrder input then (input.M : ℤ)
    else if v = targetVertex dartOrder input then -(input.M : ℤ) else 0 := by
  intro v
  obtain ⟨⟨u, side⟩, rfl⟩ := (input.iso dartOrder).vertex.surjective v
  rw [(input.iso dartOrder).demand]
  simp only [sourceVertex, targetVertex, Equiv.apply_eq_iff_eq]
  cases side <;> simp [Request.original, splitNetwork, splitDemand] <;> split_ifs <;> simp_all

end BuyAtBulkTight.Solver.ExecutableOrderedRequest
