import BuyAtBulkTight.Solver.ExecutableOrderedResponse
import BuyAtBulkTight.Solver.ExecutableOrderedQueryLayout
import BuyAtBulkTight.Solver.SequentialGraphModel

set_option autoImplicit false

/-!
# Exact masked prices for the physically ordered response

Each query uses the actual numbered input/output vertices and the original
retained rental/opening cells. Its value is the saturation-masked price of
the same first result and second label traversal used by the response
correctness proof. This is a representation refinement of those actual
machine outputs, not an equality with another optimum selection.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedResponse

open Sequential ExecutableSplitNumbering ExecutableOrderedSplitLayout
open WordRAM MinCostFlow.Scaling.Machine
open scoped BigOperators

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d)
  (input : Request G) (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _
local instance : Nonempty (G.Path input.source input.target) := ⟨input.path⟩

def query (coefficient : ℕ) (v : Fin n) : ExecutablePriceArray.Query (input.network dartOrder).toInstance.n where
  inputVertex := (input.network dartOrder).vertexEquiv ((input.iso dartOrder).vertex (v, false))
  outputVertex := (input.network dartOrder).vertexEquiv ((input.iso dartOrder).vertex (v, true))
  rentalCell := coefficient + 3 * v.val + 2
  openingCell := coefficient + 3 * v.val
  rental := (input.rental v).toNat
  opening := openingUnits input.M input.opening v

def queries (coefficient : ℕ) : List (ExecutablePriceArray.Query (input.network dartOrder).toInstance.n) :=
  List.ofFn (query dartOrder input coefficient)

theorem query_words (coefficient : ℕ) (v : Fin n) :
    (query dartOrder input coefficient v).words =
      [2 * v.val, 2 * v.val + 1, coefficient + 3 * v.val + 2, coefficient + 3 * v.val] := by
  simp only [query, ExecutablePriceArray.Query.words, Request.network, Request.iso]
  erw [encoded_vertex, encoded_vertex]
  simp only [vertexNumber_false, vertexNumber_true]

theorem queries_input_words (coefficient : ℕ) :
    ExecutableOrderedQueryRecords.outputWords 0 coefficient n =
      ExecutablePriceArray.inputWords (queries dartOrder input coefficient) := by
  rw [ExecutableOrderedQueryLayout.outputWords_ofFn]
  simp only [ExecutablePriceArray.inputWords, queries, List.flatMap, List.map_ofFn,
    Function.comp_def, query_words, Nat.zero_add]

theorem queries_stored (coefficient heap : ℕ) (mem : ℕ → ℕ)
    (inputAt : ListAt mem coefficient (ExecutableOrderedResourceArcs.inputWords
      (vertexRecords input.M input.opening input.buying input.rental)))
    (before : coefficient + 3 * n ≤ heap) :
    ∀ q ∈ queries dartOrder input coefficient, q.StoredBelow mem heap := by
  intro q member
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
  have within : v.val < (vertexRecords input.M input.opening input.buying input.rental).length := by
    simpa only [vertexRecords_length] using v.isLt
  have rentalAt := inputAt (3 * v.val + 2) (by
    rw [ExecutableOrderedResourceArcs.inputWords_length, vertexRecords_length]
    have bound := v.isLt
    omega)
  have openingAt := inputAt (3 * v.val + 0) (by
    rw [ExecutableOrderedResourceArcs.inputWords_length, vertexRecords_length]
    have bound := v.isLt
    omega)
  rw [ExecutableOrderedQueryLayout.coefficient_get _ _ within (⟨2, by decide⟩ : Fin 3)] at rentalAt
  rw [ExecutableOrderedQueryLayout.coefficient_get _ _ within (⟨0, by decide⟩ : Fin 3)] at openingAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [query, vertexRecords, vertexRecord, ExecutableOrderedResourceArcs.VertexRecord.words,
      Nat.add_assoc] using rentalAt
  · simpa [query, vertexRecords, vertexRecord, ExecutableOrderedResourceArcs.VertexRecord.words] using openingAt
  · change coefficient + 3 * v.val + 2 < heap
    have bound := v.isLt
    omega
  · change coefficient + 3 * v.val < heap
    have bound := v.isLt
    omega

def price (v : Fin n) : ℤ :=
  if input.M ≤ openingUnits input.M input.opening v then 0
  else max (potential dartOrder input solver coins (v, false) -
    potential dartOrder input solver coins (v, true) - input.rental v) 0

theorem query_price (coefficient : ℕ) (v : Fin n) :
    (query dartOrder input coefficient v).price input.M (labels dartOrder input solver coins) =
      (price dartOrder input solver coins v).toNat := by
  have value := ExecutableMaskedPrice.value_cast input.M
    (openingUnits input.M input.opening v) (input.rental v).toNat
    (potential dartOrder input solver coins (v, false))
    (potential dartOrder input solver coins (v, true))
  rw [Int.toNat_of_nonneg (input.rental_nonnegative v)] at value
  exact congrArg Int.toNat value

theorem output_words (coefficient : ℕ) :
    ExecutablePriceArray.outputWords input.M (labels dartOrder input solver coins)
      (queries dartOrder input coefficient) = List.ofFn (fun v => (price dartOrder input solver coins v).toNat) := by
  simp only [ExecutablePriceArray.outputWords, queries, List.map_ofFn, Function.comp_def,
    query_price]

theorem price_cast (v : Fin n) :
    (price dartOrder input solver coins v : ℝ) =
      if 1 ≤ input.opening v then 0 else splitPrice input.rental (potential dartOrder input solver coins) v := by
  have saturation : input.M ≤ openingUnits input.M input.opening v ↔ 1 ≤ input.opening v := by
    have positive : (0 : ℝ) < input.M := by exact_mod_cast input.positive
    rw [← Nat.cast_le (α := ℝ), openingUnits_cast input.positive input.opening input.grid v]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ positive :
      (input.M : ℝ) * 1 ≤ (input.M : ℝ) * input.opening v ↔ 1 ≤ input.opening v)
  simp only [price, saturation, Int.cast_ite, Int.cast_zero, Int.cast_max, Int.cast_sub,
    splitPrice, splitDifference, excessPrice]

namespace Request

def system (input : Request G) := graphResourceSystem (fun _ : Fin 1 => G)
  (fun _ => input.source) (fun _ => input.target) input.buying (fun _ => input.rental)
  input.buying_nonnegative (fun _ => input.rental_nonnegative)

end Request

/-- The existing sequential response type, instantiated with exactly the
flow decoder and masked traversal price from this physical execution. -/
def response : input.system.ExcessResponse 0 input.opening := by
  letI : ∀ _ : Fin 1, Nonempty (G.Path input.source input.target) := fun _ => ⟨input.path⟩
  have identity := raw_identity dartOrder input solver coins
  exact responseFromGraphIdentity (fun _ : Fin 1 => G) (fun _ => input.source) (fun _ => input.target)
    input.buying (fun _ => input.rental) input.buying_nonnegative (fun _ => input.rental_nonnegative)
    0 input.opening (pathFlow dartOrder input solver coins)
    (splitPrice input.rental (potential dartOrder input solver coins))
    (fun v => (identity.1 v).1) (fun v => (identity.1 v).2) identity.2

theorem response_flow : (response dartOrder input solver coins).flow = pathFlow dartOrder input solver coins := rfl

theorem response_price (v : Fin n) :
    (response dartOrder input solver coins).price v = (price dartOrder input solver coins v : ℝ) := by
  exact (price_cast dartOrder input solver coins v).symm

/-- The complete integer price array has the exact masked primal/dual
identity needed by the sequential update, for the same first-flow decoder. -/
theorem masked_identity :
    graphExcessCost G input.buying input.rental input.opening (pathFlow dartOrder input solver coins) =
      graphDistance G input.source input.target
        (fun v => (input.rental v : ℝ) + (price dartOrder input solver coins v : ℝ)) -
        ∑ v, (price dartOrder input solver coins v : ℝ) * input.opening v := by
  have identity := (response dartOrder input solver coins).primal_dual
  simpa only [Request.system, graphResourceSystem_excessCost, graphResourceSystem_distance,
    response_flow, response_price] using identity

theorem Request.upper_natAbs (input : Request G) (dartOrder : G.Dart ≃ Fin d) :
    ∀ a, ((input.network dartOrder).upper a).natAbs ≤ 2 * input.M := by
  intro a
  obtain ⟨original, rfl⟩ := (input.iso dartOrder).arc.surjective a
  rw [(input.iso dartOrder).upper]
  have capacity := splitCapacity_bounds_for_perturbation G input.positive input.opening input.grid input.cap original
  change (splitCapacity G input.M input.opening original).natAbs ≤ 2 * input.M
  have bound : ((splitCapacity G input.M input.opening original).natAbs : ℤ) ≤ (2 * input.M : ℕ) := by
    rw [Int.natAbs_of_nonneg capacity.1]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using capacity.2
  exact_mod_cast bound

/-- The existing two-call syntax returns this exact first array and this
complete masked price array. Its canonical input and query layouts are
those produced by the preceding ordered construction lemmas. -/
theorem machine_contract (coefficient w C : ℕ) :
    let N := input.network dartOrder
    let qs := queries dartOrder input coefficient
    let certified := ExecutableTwoCallPrices.contract N (2 * input.M) solver coins
      (input.feasible dartOrder) w C input.M qs
    MeetsContract w (ExecutableTwoCallPrices.program solver) 0
      { pre := certified.pre
        post := fun args mem returned mem' => returned < 2 ^ w ∧
          mem' (args.getD 7 0) = ExecutableMinCostFlowArray.outputBase solver (N.perturbed (2 * input.M))
            coins (args.getD 7 0) ∧
          ListAt mem' (mem' (args.getD 7 0))
            (ExecutableOutputFlow.flowValues (N.perturbed (2 * input.M)) (first dartOrder input solver coins).flow) ∧
          ∃ priceStart, returned = priceStart + n ∧ 0 < priceStart ∧
            ListAt mem' priceStart (List.ofFn (fun v => (price dartOrder input solver coins v).toNat)) ∧
            SignedTableAt mem' (mem' (priceStart - 1)) (labels dartOrder input solver coins) ∧
            ZeroFrom mem' returned ∧ ∀ address < args.getD 7 0, mem' address = mem address
        cost := certified.cost } := by
  dsimp only
  have original := ExecutableTwoCallPrices.program_meetsContract (input.network dartOrder) (2 * input.M)
    solver coins (input.feasible dartOrder) w C input.M (input.zero_lower dartOrder)
    (input.upper_natAbs dartOrder) (queries dartOrder input coefficient)
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, bound⟩
  change outcome.value < 2 ^ w ∧
    finalState.mem (args.getD 7 0) = ExecutableMinCostFlowArray.outputBase solver
      ((input.network dartOrder).perturbed (2 * input.M)) coins (args.getD 7 0) ∧
    ListAt finalState.mem (finalState.mem (args.getD 7 0))
      (ExecutableOutputFlow.flowValues ((input.network dartOrder).perturbed (2 * input.M))
        (first dartOrder input solver coins).flow) ∧
    ∃ priceStart, outcome.value = priceStart + (queries dartOrder input coefficient).length ∧ 0 < priceStart ∧
      ListAt finalState.mem priceStart (ExecutablePriceArray.outputWords input.M
        (labels dartOrder input solver coins) (queries dartOrder input coefficient)) ∧
      SignedTableAt finalState.mem (finalState.mem (priceStart - 1)) (labels dartOrder input solver coins) ∧
      ZeroFrom finalState.mem outcome.value ∧ ∀ address < args.getD 7 0, finalState.mem address = mem address at post
  rw [output_words] at post
  simpa only [queries, List.length_ofFn] using post

end BuyAtBulkTight.Solver.ExecutableOrderedResponse

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.output_words
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.masked_identity
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.machine_contract
