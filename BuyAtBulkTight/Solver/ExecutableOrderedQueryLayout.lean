import BuyAtBulkTight.Solver.ExecutableOrderedSplitInput
import BuyAtBulkTight.Solver.ExecutablePriceArray

set_option autoImplicit false

/-!
# The produced queries point to the same retained coefficients

The physical query writer is identified with the exact query type consumed
by the masked-price scan. Every rental/opening address points to the
corresponding scalar in the retained three-word vertex record. The full
split-input producer preserves those cells while constructing its graph
and queries.
-/

namespace BuyAtBulkTight.Solver.ExecutableOrderedQueryLayout

open WordRAM MinCostFlow.Scaling.Machine
open ExecutableOrderedResourceArcs (VertexRecord)

theorem outputWords_ofFn (start coefficient count : ℕ) :
    ExecutableOrderedQueryRecords.outputWords start coefficient count =
      (List.ofFn (fun i : Fin count =>
        [2 * (start + i.val), 2 * (start + i.val) + 1,
          coefficient + 3 * i.val + 2, coefficient + 3 * i.val])).flatten := by
  induction count generalizing start coefficient with
  | zero => rfl
  | succ count induction =>
      rw [ExecutableOrderedQueryRecords.outputWords, List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.mul_zero]
      rw [induction]
      congr 2
      apply congrArg List.ofFn
      funext i
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem coefficient_get (vertices : List VertexRecord) (i : ℕ) (within : i < vertices.length) (field : Fin 3) :
    (ExecutableOrderedResourceArcs.inputWords vertices)[3 * i + field.val]'(by
      rw [ExecutableOrderedResourceArcs.inputWords_length]
      have bound := field.isLt
      omega) = vertices[i].words[field.val]'(by change field.val < 3; exact field.isLt) := by
  induction vertices generalizing i with
  | nil => simp at within
  | cons vertex vertices induction =>
      cases i with
      | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, ExecutableOrderedResourceArcs.inputWords, List.flatMap_cons]
          rw [List.getElem_append_left (by change field.val < 3; exact field.isLt)]
          rfl
      | succ i =>
          have tailWithin : i < vertices.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within
          simp only [ExecutableOrderedResourceArcs.inputWords, List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (by change 3 ≤ 3 * (i + 1) + field.val; omega)]
          have index : 3 * (i + 1) + field.val - vertex.words.length = 3 * i + field.val := by
            change 3 * (i + 1) + field.val - 3 = 3 * i + field.val
            omega
          simpa only [index, ExecutableOrderedResourceArcs.inputWords] using induction i tailWithin

def query (vertices : List VertexRecord) (coefficient : ℕ) (v : Fin vertices.length) :
    ExecutablePriceArray.Query (2 * vertices.length) where
  inputVertex := ⟨2 * v.val, by have bound := v.isLt; omega⟩
  outputVertex := ⟨2 * v.val + 1, by have bound := v.isLt; omega⟩
  rentalCell := coefficient + 3 * v.val + 2
  openingCell := coefficient + 3 * v.val
  rental := vertices[v.val].rental
  opening := vertices[v.val].opening

def queries (vertices : List VertexRecord) (coefficient : ℕ) :
    List (ExecutablePriceArray.Query (2 * vertices.length)) := List.ofFn (query vertices coefficient)

theorem query_words (vertices : List VertexRecord) (coefficient : ℕ) :
    ExecutableOrderedQueryRecords.outputWords 0 coefficient vertices.length =
      ExecutablePriceArray.inputWords (queries vertices coefficient) := by
  rw [outputWords_ofFn]
  simp only [ExecutablePriceArray.inputWords, queries, List.flatMap, List.map_ofFn,
    Function.comp_def, query, ExecutablePriceArray.Query.words, Nat.zero_add]

theorem queries_stored (vertices : List VertexRecord) (coefficient heap : ℕ) (mem : ℕ → ℕ)
    (inputAt : ListAt mem coefficient (ExecutableOrderedResourceArcs.inputWords vertices))
    (before : coefficient + 3 * vertices.length ≤ heap) :
    ∀ q ∈ queries vertices coefficient, q.StoredBelow mem heap := by
  intro q member
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
  have within := v.isLt
  have rentalAt := inputAt (3 * v.val + 2) (by rw [ExecutableOrderedResourceArcs.inputWords_length]; omega)
  have openingAt := inputAt (3 * v.val + 0) (by rw [ExecutableOrderedResourceArcs.inputWords_length]; omega)
  rw [coefficient_get vertices v.val within (⟨2, by decide⟩ : Fin 3)] at rentalAt
  rw [coefficient_get vertices v.val within (⟨0, by decide⟩ : Fin 3)] at openingAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [query, Nat.add_assoc, VertexRecord.words] using rentalAt
  · simpa [query, Nat.add_zero, VertexRecord.words] using openingAt
  · change coefficient + 3 * v.val + 2 < heap
    omega
  · change coefficient + 3 * v.val < heap
    omega

/-- The complete physical producer supplies the exact price-scan query
array and proves the retained cells it references still contain the same
opening and rental scalars. -/
theorem query_records_contract (w M : ℕ) (positive : 0 < M)
    (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) :
    let certified := ExecutableOrderedSplitInput.contract w M vertices darts
    MeetsContract w ExecutableOrderedSplitInput.program 0
      { pre := certified.pre
        post := fun args mem returned mem' =>
          returned = args.getD 5 0 + 2 + 14 * vertices.length + 5 * darts.length ∧
          ListAt mem' (args.getD 5 0) (ExecutableOrderedSplitInput.graphWords M vertices darts) ∧
          ListAt mem' (args.getD 5 0 + (ExecutableOrderedSplitInput.graphWords M vertices darts).length)
            (ExecutablePriceArray.inputWords (queries vertices (args.getD 0 0))) ∧
          (∀ q ∈ queries vertices (args.getD 0 0), q.StoredBelow mem' (args.getD 5 0)) ∧
          ZeroFrom mem' returned ∧ ∀ address < args.getD 5 0, mem' address = mem address
        cost := certified.cost } := by
  dsimp only
  have original := ExecutableOrderedSplitInput.program_meetsContract w M positive vertices darts
  intro args mem pos coins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := original args mem pos coins words pre
  obtain ⟨coefficient, directed, heap, rfl, coefficientAt, coefficientBefore, _⟩ := pre
  change outcome.value = heap + 2 + 14 * vertices.length + 5 * darts.length ∧
    ListAt finalState.mem heap (ExecutableOrderedSplitInput.graphWords M vertices darts) ∧
    ListAt finalState.mem (heap + (ExecutableOrderedSplitInput.graphWords M vertices darts).length)
      (ExecutableOrderedQueryRecords.outputWords 0 coefficient vertices.length) ∧
    ZeroFrom finalState.mem outcome.value ∧ (∀ address < heap, finalState.mem address = mem address) at post
  obtain ⟨returned_eq, graphAt, queriesAt, fresh, frame⟩ := post
  have coefficientsAt := coefficientAt.of_agree_below
    (by rw [ExecutableOrderedResourceArcs.inputWords_length]; exact coefficientBefore) frame
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, bound⟩
  change outcome.value = heap + 2 + 14 * vertices.length + 5 * darts.length ∧
    ListAt finalState.mem heap (ExecutableOrderedSplitInput.graphWords M vertices darts) ∧
    ListAt finalState.mem (heap + (ExecutableOrderedSplitInput.graphWords M vertices darts).length)
      (ExecutablePriceArray.inputWords (queries vertices coefficient)) ∧
    (∀ q ∈ queries vertices coefficient, q.StoredBelow finalState.mem heap) ∧
    ZeroFrom finalState.mem outcome.value ∧ (∀ address < heap, finalState.mem address = mem address)
  refine ⟨returned_eq, graphAt, ?_,
    queries_stored vertices coefficient heap finalState.mem coefficientsAt coefficientBefore, fresh, frame⟩
  rw [← query_words]
  exact queriesAt

end BuyAtBulkTight.Solver.ExecutableOrderedQueryLayout

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedQueryLayout.query_records_contract
