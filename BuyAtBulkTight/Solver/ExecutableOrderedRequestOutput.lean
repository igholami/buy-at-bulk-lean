import BuyAtBulkTight.Solver.ExecutableOrderedRequestRun

set_option autoImplicit false

/-!
# Observable outputs of the complete ordered request program

The first array is located using the canonical input descriptor that the
program wrote at the end of the split graph/query block. The final return
value and vertex count locate the price array; its preceding cell contains
the signed-label pointer. Each abstract split-arc value is read from its
explicit physical index in that one returned array.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedRequest

open WordRAM MinCostFlow.Scaling.Machine
open Sequential ExecutableOrderedResponse ExecutableSplitNumbering ExecutableOrderedSplitLayout

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

/-- Read the descriptor's input pointer and encoded length, then the
first-flow pointer written at that canonical input's end. -/
def firstArray (n d heap : ℕ) (mem : ℕ → ℕ) : ℕ :=
  mem (mem (splitEnd n d heap) + mem (splitEnd n d heap + 1))

theorem read_first_array {mem : ℕ → ℕ} {address : ℕ}
    (stored : ListAt mem address (ExecutableOutputFlow.flowValues
      ((input.network dartOrder).perturbed (2 * input.M)) (first dartOrder input solver coins).flow))
    (a : SplitArc G) :
    (mem (address + (arcNumber G dartOrder a).val) : ℤ) = (decodedFirst dartOrder input solver coins).flow a := by
  let N := input.network dartOrder
  let P := N.perturbed (2 * input.M)
  have nonnegative := ExecutableOutputFlow.result_nonnegative P (first dartOrder input solver coins)
    (input.zero_lower dartOrder)
  have read := ExecutableOutputFlow.read_flowValues P nonnegative stored
  have entry := congrFun read ((input.iso dartOrder).arc a)
  change (mem (address + (P.arcEquiv ((input.iso dartOrder).arc a)).val) : ℤ) =
    (first dartOrder input solver coins).flow ((input.iso dartOrder).arc a) at entry
  have index := encoded_arc G dartOrder input.M input.opening input.buying input.rental input.source input.target a
  change (P.arcEquiv ((input.iso dartOrder).arc a)).val = (arcNumber G dartOrder a).val at index
  rw [index] at entry
  exact entry

def Output (w heap returned : ℕ) (before after : ℕ → ℕ) : Prop :=
  returned < 2 ^ w ∧ 0 < returned - n ∧
  ListAt after (returned - n) (List.ofFn (fun v => (price dartOrder input solver coins v).toNat)) ∧
  SignedTableAt after (after (returned - n - 1)) (labels dartOrder input solver coins) ∧
  (∀ a : SplitArc G, (after (firstArray n d heap after + (arcNumber G dartOrder a).val) : ℤ) =
    (decodedFirst dartOrder input solver coins).flow a) ∧
  ZeroFrom after returned ∧ ∀ address < heap, after address = before address

theorem post_output (w C coefficient directed heap returned : ℕ) (before after : ℕ → ℕ)
    (post : (contract dartOrder input solver coins w C).post
      [coefficient, n, directed, d, input.source.val, input.target.val, input.M, heap] before returned after) :
    Output dartOrder input solver coins w heap returned before after := by
  obtain ⟨builtMemory, builtFrame, preparedPost⟩ := post
  let N := input.network dartOrder
  let start := ExecutableFirstCanonicalInput.inputStart N (2 * input.M) input.M
    (sourceVertex dartOrder input) (targetVertex dartOrder input) (splitEnd n d heap)
  let endInput := start + (N.perturbed (2 * input.M)).toInstance.encode.length
  let qs := queries dartOrder input coefficient
  change returned < 2 ^ w ∧
    after (splitEnd n d heap) = start ∧
    after (splitEnd n d heap + 1) = (N.perturbed (2 * input.M)).toInstance.encode.length ∧
    after (splitEnd n d heap + 2) = MinCostFlow.Num.base (N.perturbed (2 * input.M)).toInstance.limbWidth ∧
    ListAt after (after (splitEnd n d heap)) (N.perturbed (2 * input.M)).toInstance.encode ∧
    after endInput = ExecutableMinCostFlowArray.outputBase solver (N.perturbed (2 * input.M)) coins endInput ∧
    ListAt after (after endInput) (ExecutableOutputFlow.flowValues (N.perturbed (2 * input.M))
      (first dartOrder input solver coins).flow) ∧
    ∃ priceStart, returned = priceStart + qs.length ∧ 0 < priceStart ∧
      ListAt after priceStart (ExecutablePriceArray.outputWords input.M (labels dartOrder input solver coins) qs) ∧
      SignedTableAt after (after (priceStart - 1)) (labels dartOrder input solver coins) ∧
      ZeroFrom after returned ∧ ∀ address < splitEnd n d heap, after address = builtMemory address at preparedPost
  obtain ⟨returnedWord, startAt, lengthAt, _, _, _, firstAt, priceStart, returnedEq,
    pricePositive, pricesAt, labelsAt, fresh, preparedFrame⟩ := preparedPost
  have count : qs.length = n := List.length_ofFn
  have pricePosition : returned - n = priceStart := by omega
  have actualArray : firstArray n d heap after = after endInput := by
    simp only [firstArray, startAt, lengthAt, endInput]
  have samePrices : ExecutablePriceArray.outputWords input.M (labels dartOrder input solver coins) qs =
      List.ofFn (fun v => (price dartOrder input solver coins v).toNat) := output_words dartOrder input solver coins coefficient
  rw [samePrices] at pricesAt
  refine ⟨returnedWord, by omega, ?_, ?_, ?_, fresh, ?_⟩
  · simpa only [pricePosition] using pricesAt
  · simpa only [pricePosition] using labelsAt
  · intro a
    rw [actualArray]
    exact read_first_array dartOrder input solver coins firstAt a
  · intro address below
    exact (preparedFrame address (by dsimp only [splitEnd]; omega)).trans (builtFrame address below)

/-- Concrete public output contract of the whole physical producer,
canonical first encoder, two calls, label traversal and price scan. -/
theorem output_contract (w C : ℕ) :
    MeetsContract w (program solver) 0
      { pre := (contract dartOrder input solver coins w C).pre
        post := fun args before returned after =>
          Output dartOrder input solver coins w (args.getD 7 0) returned before after
        cost := (contract dartOrder input solver coins w C).cost } := by
  have original := program_meetsContract dartOrder input solver coins w C
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := original args mem pos hostCoins words pre
  obtain ⟨coefficient, directed, heap, rfl, _⟩ := pre
  exact ⟨body, bodyAt, outcome, finalState, cost, run,
    post_output dartOrder input solver coins w C coefficient directed heap outcome.value mem finalState.mem post, bound⟩

end BuyAtBulkTight.Solver.ExecutableOrderedRequest

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedRequest.read_first_array
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedRequest.output_contract
