import BuyAtBulkTight.Solver.ExecutableOrderedResourceArcs
import BuyAtBulkTight.Solver.ExecutableOrderedTransitArcs
import BuyAtBulkTight.Solver.ExecutableOrderedQueryRecords

set_option autoImplicit false

/-!
# The complete physical ordered split graph and price-query producer

The input consists of retained `[opening,buying,rental]` records and an
ordered array of directed original endpoints. The program writes the two
graph headers, every resource arc, every transit arc, and every price query.
All original split vertices use the explicit arithmetic numbering `2*v`
and `2*v+1`; no finite permutation or path decomposition is executed.
-/

namespace BuyAtBulkTight.Solver.ExecutableOrderedSplitInput

open WordRAM MinCostFlow.Scaling.Machine ExecutableGraphRecords
open ExecutableOrderedResourceArcs (VertexRecord)

def arcs (M : ℕ) (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) : List ArcRecord :=
  ExecutableOrderedResourceArcs.resourceArcs M 0 vertices ++ darts.map (ExecutableOrderedTransitArcs.arc M)

def graphWords (M : ℕ) (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) : List ℕ :=
  2 * vertices.length :: (arcs M vertices darts).length :: ExecutableGraphRecords.inputWords (arcs M vertices darts)

theorem arcs_length (M : ℕ) (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) :
    (arcs M vertices darts).length = 2 * vertices.length + darts.length := by
  simp only [arcs, List.length_append, ExecutableOrderedResourceArcs.resourceArcs_length, List.length_map]

theorem graphWords_eq (M : ℕ) (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) :
    graphWords M vertices darts = [2 * vertices.length, 2 * vertices.length + darts.length] ++
      ExecutableOrderedResourceArcs.outputWords M 0 vertices ++ ExecutableOrderedTransitArcs.outputWords M darts := by
  simp [graphWords, arcs, ExecutableOrderedResourceArcs.resourceArcs_length, ExecutableGraphRecords.inputWords,
    ExecutableOrderedResourceArcs.outputWords, ExecutableOrderedTransitArcs.outputWords]

theorem graphWords_length (M : ℕ) (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) :
    (graphWords M vertices darts).length = 2 + 10 * vertices.length + 5 * darts.length := by
  rw [graphWords_eq]
  simp only [List.length_append, List.length_cons, List.length_nil,
    ExecutableOrderedResourceArcs.outputWords_length, ExecutableOrderedTransitArcs.outputWords_length]

/-- Arguments `[coefficientRecords, vertexCount, directedArcs, arcCount, M, heap]`. -/
def body (resources transit queries : ℕ) : Stmt :=
  .assign 6 (.bin .mul (.const 2) (.reg 1)) ;;
  .assign 7 (.bin .add (.reg 6) (.reg 3)) ;;
  .store (.reg 5) (.reg 6) ;;
  .store (.bin .add (.reg 5) (.const 1)) (.reg 7) ;;
  .call 8 resources [.reg 0, .const 0, .reg 1, .reg 4, .bin .add (.reg 5) (.const 2)] ;;
  .call 9 transit [.reg 2, .reg 3, .reg 4, .reg 8] ;;
  .call 10 queries [.const 0, .reg 1, .reg 0, .reg 9] ;;
  .ret (.reg 10)

def transitBase (b : ℕ) : ℕ := b + 1 + (ExecutableOrderedResourceArcs.module (b + 1)).length
def queryBase (b : ℕ) : ℕ := transitBase b + (ExecutableOrderedTransitArcs.module (transitBase b)).length

def module (b : ℕ) : List Stmt :=
  body (b + 1) (transitBase b) (queryBase b) ::
    (ExecutableOrderedResourceArcs.module (b + 1) ++
      (ExecutableOrderedTransitArcs.module (transitBase b) ++ ExecutableOrderedQueryRecords.module (queryBase b)))

def program : Program := ⟨module 0⟩

private theorem append_blocks {original before after : ℕ → ℕ} {output p q : ℕ}
    {previous block : List ℕ} (previousLength : previous.length = p) (blockLength : block.length = q)
    (previousAt : ListAt before output previous)
    (previousFrame : ∀ address, address < output ∨ output + p ≤ address → before address = original address)
    (blockAt : ListAt after (output + p) block)
    (blockFrame : ∀ address, address < output + p ∨ output + p + q ≤ address → after address = before address) :
    ListAt after output (previous ++ block) ∧
      ∀ address, address < output ∨ output + (p + q) ≤ address → after address = original address := by
  constructor
  · rw [listAt_append, previousLength]
    exact ⟨previousAt.of_agree_below (by rw [previousLength])
      (fun address below => blockFrame address (Or.inl below)), blockAt⟩
  · intro address outside
    exact (blockFrame address (by omega)).trans (previousFrame address (by omega))

def contract (w M : ℕ) (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) : Contract where
  pre args mem := ∃ coefficient directed heap,
    args = [coefficient, vertices.length, directed, darts.length, M, heap] ∧
    ListAt mem coefficient (ExecutableOrderedResourceArcs.inputWords vertices) ∧
    coefficient + 3 * vertices.length ≤ heap ∧
    ListAt mem directed (ExecutableOrderedTransitArcs.inputWords darts) ∧
    directed + 2 * darts.length ≤ heap ∧
    heap + 2 + 14 * vertices.length + 5 * darts.length < 2 ^ w ∧
    2 * vertices.length < 2 ^ w ∧ 2 * M < 2 ^ w ∧
    (∀ value ∈ ExecutableOrderedResourceArcs.inputWords vertices, value < 2 ^ w) ∧
    (∀ vertex ∈ vertices, vertex.rental + vertex.buying < 2 ^ w) ∧
    (∀ dart ∈ darts, dart.1 < vertices.length ∧ dart.2 < vertices.length) ∧ ZeroFrom mem heap
  post args mem returned mem' :=
    returned = args.getD 5 0 + 2 + 14 * vertices.length + 5 * darts.length ∧
    ListAt mem' (args.getD 5 0) (graphWords M vertices darts) ∧
    ListAt mem' (args.getD 5 0 + (graphWords M vertices darts).length)
      (ExecutableOrderedQueryRecords.outputWords 0 (args.getD 0 0) vertices.length) ∧
    ZeroFrom mem' returned ∧ ∀ address < args.getD 5 0, mem' address = mem address
  cost _ _ := 500 * vertices.length + 180 * darts.length + 250

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (M : ℕ) (positive : 0 < M)
    (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) :
    MeetsContract w host b (contract w M vertices darts) := by
  have installedRest := hasAt_append_right (hasAt_tail installed)
  have resourceCall := ExecutableOrderedResourceArcs.meetsContract (w := w)
    (hasAt_append_left (hasAt_tail installed)) M 0 positive vertices
  have transitCall := ExecutableOrderedTransitArcs.meetsContract (w := w)
    (hasAt_append_left installedRest) M positive darts
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨coefficient, directed, heap, rfl, coefficientAt, coefficientBefore, directedAt, directedBefore,
    space, splitVerticesWord, capacityWord, fieldsWord, totalsWord, endpoints, fresh⟩ := pre
  let n := vertices.length
  let d := darts.length
  let resourceEnd := heap + 2 + 10 * n
  let graphEnd := resourceEnd + 5 * d
  have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
  have directedWord : directed < 2 ^ w := words directed (by simp)
  have nWord : n < 2 ^ w := words _ (by simp [n])
  have dWord : d < 2 ^ w := words _ (by simp [d])
  have MWord : M < 2 ^ w := words M (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  change 2 * n < 2 ^ w at splitVerticesWord
  change heap + 2 + 14 * n + 5 * d < 2 ^ w at space
  have oneWord : 1 < 2 ^ w := by omega
  have twoWord : 2 < 2 ^ w := by omega
  have countWord : 2 * n + d < 2 ^ w := by omega
  have headerWord : heap + 1 < 2 ^ w := by omega
  have headerEndWord : heap + 2 < 2 ^ w := by omega
  have resourceEndWord : resourceEnd < 2 ^ w := by dsimp only [resourceEnd]; omega
  have graphEndWord : graphEnd < 2 ^ w := by dsimp only [graphEnd, resourceEnd]; omega
  have queryEndWord : graphEnd + 4 * n < 2 ^ w := by dsimp only [graphEnd, resourceEnd]; omega
  have queryCall := ExecutableOrderedQueryRecords.meetsContract oneWord
    (hasAt_append_right installedRest) 0 n coefficient
  have resourceLength := ExecutableOrderedResourceArcs.outputWords_length M 0 vertices
  have transitLength := ExecutableOrderedTransitArcs.outputWords_length M darts
  have coefficientLength := ExecutableOrderedResourceArcs.inputWords_length vertices
  have directedLength := ExecutableOrderedTransitArcs.inputWords_length darts
  have transitEndpoints : ∀ dart ∈ darts, 2 * dart.1 + 1 < 2 ^ w ∧ 2 * dart.2 < 2 ^ w := by
    intro dart member
    have bound := endpoints dart member
    change dart.1 < n ∧ dart.2 < n at bound
    omega
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := 2 * n) (by eval_expr) ?_
  refine runs_seq_assign_le (v := 2 * n + d) (by eval_expr) ?_
  refine runs_seq_store_le (x := heap) (v := 2 * n) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := heap + 1) (v := 2 * n + d) (by eval_expr) (by eval_expr) ?_
  let headerMemory := Function.update (Function.update mem heap (2 * n)) (heap + 1) (2 * n + d)
  have headersAt : ListAt headerMemory heap [2 * n, 2 * n + d] := by
    rw [listAt_cons, listAt_singleton]
    simp [headerMemory, Function.update]
  have headersFrame : ∀ address, address < heap ∨ heap + 2 ≤ address → headerMemory address = mem address := by
    intro address outside
    dsimp only [headerMemory]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have coefficientsAt := coefficientAt.of_agree_below
    (by rw [coefficientLength]; exact coefficientBefore)
    (fun address below => headersFrame address (Or.inl below))
  refine runs_seq_call_le resourceCall (vs := [coefficient, 0, n, M, heap + 2])
    (by eval_expr) (by wram_words)
    ⟨coefficient, heap + 2, rfl, coefficientsAt, by rw [coefficientLength]; omega,
      resourceEndWord, by simpa only [Nat.zero_add] using splitVerticesWord, capacityWord, fieldsWord, totalsWord⟩ ?_
  intro returnedResource resourceMemory resourcePos resourcePost
  change returnedResource = resourceEnd ∧
    ListAt resourceMemory (heap + 2) (ExecutableOrderedResourceArcs.outputWords M 0 vertices) ∧
    (∀ address, address < heap + 2 ∨ resourceEnd ≤ address → resourceMemory address = headerMemory address) at resourcePost
  obtain ⟨returnedResource_eq, resourcesAt, resourcesFrame⟩ := resourcePost
  subst returnedResource
  have withResources := append_blocks (p := 2) (q := 10 * n) rfl resourceLength
    headersAt headersFrame resourcesAt resourcesFrame
  have dartsAt := directedAt.of_agree_below
    (by rw [directedLength]; exact directedBefore)
    (fun address below => withResources.2 address (Or.inl below))
  refine runs_seq_call_le transitCall (vs := [directed, d, M, resourceEnd])
    (by eval_expr) (by wram_words)
    ⟨directed, resourceEnd, rfl, dartsAt, by rw [directedLength]; dsimp only [resourceEnd]; omega,
      graphEndWord, capacityWord, transitEndpoints⟩ ?_
  intro returnedGraph graphMemory graphPos graphPost
  change returnedGraph = graphEnd ∧ ListAt graphMemory resourceEnd (ExecutableOrderedTransitArcs.outputWords M darts) ∧
    (∀ address, address < resourceEnd ∨ graphEnd ≤ address → graphMemory address = resourceMemory address) at graphPost
  obtain ⟨returnedGraph_eq, transitAt, transitFrame⟩ := graphPost
  subst returnedGraph
  have withTransit := append_blocks (p := 2 + 10 * n) (q := 5 * d)
    (by simp only [List.length_append, List.length_cons, List.length_nil, resourceLength, n]) transitLength
    withResources.1 withResources.2 (by simpa only [resourceEnd, Nat.add_assoc] using transitAt)
    (by simpa only [graphEnd, resourceEnd, Nat.add_assoc] using transitFrame)
  have graphAt : ListAt graphMemory heap (graphWords M vertices darts) := by
    rw [graphWords_eq]
    exact withTransit.1
  refine runs_seq_call_le queryCall (vs := [0, n, coefficient, graphEnd])
    (by eval_expr) (by wram_words)
    ⟨graphEnd, rfl, by dsimp only [graphEnd, resourceEnd]; omega,
      by simpa only [Nat.zero_add] using splitVerticesWord, queryEndWord⟩ ?_
  intro returned finalMemory finalPos queryPost
  change returned = graphEnd + 4 * n ∧
    ListAt finalMemory graphEnd (ExecutableOrderedQueryRecords.outputWords 0 coefficient n) ∧
    (∀ address, address < graphEnd ∨ graphEnd + 4 * n ≤ address → finalMemory address = graphMemory address) at queryPost
  obtain ⟨returned_eq, queriesAt, queryFrame⟩ := queryPost
  have returnedWord : returned < 2 ^ w := by omega
  have graphBeforeQueries : heap + (graphWords M vertices darts).length = graphEnd := by
    rw [graphWords_length]
    dsimp only [graphEnd, resourceEnd, n, d]
    omega
  have finalGraph : ListAt finalMemory heap (graphWords M vertices darts) :=
    graphAt.of_agree_below graphBeforeQueries.le (fun address below => queryFrame address (Or.inl below))
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨by change returned = heap + 2 + 14 * n + 5 * d; dsimp only [graphEnd, resourceEnd] at returned_eq; omega,
      finalGraph, ?_, ?_, ?_⟩
    · change ListAt finalMemory (heap + (graphWords M vertices darts).length)
        (ExecutableOrderedQueryRecords.outputWords 0 coefficient n)
      rw [graphBeforeQueries]
      exact queriesAt
    · intro address after
      change returned ≤ address at after
      change finalMemory address = 0
      rw [queryFrame address (Or.inr (by omega)), withTransit.2 address (Or.inr (by dsimp only [graphEnd, resourceEnd] at returned_eq; omega))]
      exact fresh address (by dsimp only [graphEnd, resourceEnd] at returned_eq; omega)
    · intro address below
      change address < heap at below
      change finalMemory address = mem address
      rw [queryFrame address (Or.inl (by dsimp only [graphEnd, resourceEnd]; omega)),
        withTransit.2 address (Or.inl below)]
  · simp only [contract, ExecutableOrderedResourceArcs.contract, ExecutableOrderedTransitArcs.contract,
      ExecutableOrderedQueryRecords.contract, Expr.size_reg, Expr.size_bin, Expr.size_load,
      Expr.size_const, argsSize_cons, argsSize_nil, n, d]
    omega

theorem program_meetsContract (w M : ℕ) (positive : 0 < M)
    (vertices : List VertexRecord) (darts : List (ℕ × ℕ)) :
    MeetsContract w program 0 (contract w M vertices darts) :=
  meetsContract (hasAt_self (module 0)) M positive vertices darts

end BuyAtBulkTight.Solver.ExecutableOrderedSplitInput

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedSplitInput.meetsContract
