import BuyAtBulkTight.Solver.ExecutableResultPrices

set_option autoImplicit false

/-!
# One recovery followed by the complete price scan

The first-flow array determines the residual graph, second MCF input,
decoded second flow and recovered labels. The program then loads that
recovery's trailer pointer through the price scanner and writes every query
price. There is one recovery call for the entire array, and every allocation
and scan instruction is counted.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableResidualPrices

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableMinCostFlow ExecutableRecoveredArrayLabels ExecutableRecordRecovery

/-- Arguments `[originalGraph, firstFlowArray, queries, count, M, heap]`. -/
def body (recovery priceArray : ℕ) : Stmt :=
  .call 6 recovery [.reg 0, .reg 1, .reg 5] ;;
  .call 7 priceArray [.reg 2, .reg 3, .reg 6, .reg 4, .reg 6] ;;
  .ret (.reg 7)

def priceBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  b + 1 + (ExecutableResidualOutput.module solver (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (priceBase solver b) ::
    (ExecutableResidualOutput.module solver (b + 1) ++ ExecutablePriceArray.module (priceBase solver b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (flow : A → ℤ)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

def labels : Fin N.toInstance.n → ℤ :=
  fun v => N.recoveredPotential (fun a => (flow a : ℝ))
    (routingResult solver coins N (fun a => (flow a : ℝ))).flow (N.vertexEquiv.symm v)

def contract (w C M : ℕ) (queries : List (ExecutablePriceArray.Query N.toInstance.n)) : Contract where
  pre args mem := ∃ graph firstArray queryArray heap,
    args = [graph, firstArray, queryArray, queries.length, M, heap] ∧
    (ExecutableResidualOutput.contract N flow solver coins w C).pre [graph, firstArray, heap] mem ∧
    ListAt mem queryArray (ExecutablePriceArray.inputWords queries) ∧
    queryArray + (ExecutablePriceArray.inputWords queries).length ≤ heap ∧
    (∀ q ∈ queries, q.StoredBelow mem heap) ∧ (∀ q ∈ queries, q.Fits w (labels N flow solver coins)) ∧
    labelNodes (N.recoveryGraph (fun a => (flow a : ℝ))).n
      ((execution solver coins N (fun a => (flow a : ℝ))).outputBase
        (ExecutableResidualOutput.inputEnd N flow heap) + (N.recoveryGraph (fun a => (flow a : ℝ))).m) +
      6 * (N.recoveryGraph (fun a => (flow a : ℝ))).m + 1 + queries.length < 2 ^ w
  post args mem returned mem' := returned < 2 ^ w ∧ ∃ priceStart,
      returned = priceStart + queries.length ∧ 0 < priceStart ∧
      ListAt mem' priceStart (ExecutablePriceArray.outputWords M (labels N flow solver coins) queries) ∧
      SignedTableAt mem' (mem' (priceStart - 1)) (labels N flow solver coins) ∧
      ZeroFrom mem' returned ∧ ∀ address < args.getD 5 0, mem' address = mem address
  cost _ _ := (ExecutableResidualOutput.contract N flow solver coins w C).cost [] (fun _ => 0) +
    450 * queries.length + 70

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (C M : ℕ)
    (queries : List (ExecutablePriceArray.Query N.toInstance.n)) :
    MeetsContract w host b (contract N flow solver coins w C M queries) := by
  have recoveryCall := ExecutableResidualOutput.meetsContract N flow solver coins (w := w)
    (hasAt_append_left (hasAt_tail installed)) zeroLower feasible C
  have priceCall := ExecutablePriceArray.meetsContract (w := w)
    (hasAt_append_right (hasAt_tail installed)) M (labels N flow solver coins) queries
  let raw := fun a => (flow a : ℝ)
  let J := N.recoveryGraph raw
  let X := execution solver coins N raw
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨graph, firstArray, queryArray, heap, rfl, recoveryPre, queryAt, queryBefore, stored, fits, priceSpace⟩ := pre
  let start := X.outputBase (ExecutableResidualOutput.inputEnd N flow heap)
  change labelNodes J.n (start + J.m) + 6 * J.m + 1 + queries.length < 2 ^ w at priceSpace
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have firstArrayWord : firstArray < 2 ^ w := words firstArray (by simp)
  have queryArrayWord : queryArray < 2 ^ w := words queryArray (by simp)
  have countWord : queries.length < 2 ^ w := words queries.length (by simp)
  have MWord : M < 2 ^ w := words M (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have smallWords : 8 < 2 ^ w := by
    obtain ⟨⟨_, _, budget⟩, _⟩ := recoveryPre
    exact budget.smallWords
  have heapBeforeStart : heap ≤ start := by
    change heap ≤ heap + J.solverWords.length +
      (ExecutableRecoveryRecordBuilder.recordWords N raw).length + (inputInstance N raw).encode.length +
      1 + 2 ^ wordSize solver.wordConstant X.input + X.output.length
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))
  apply runs_start_le
  unfold body
  refine runs_seq_call_le recoveryCall (vs := [graph, firstArray, heap])
    (by eval_expr) (by wram_words) recoveryPre ?_
  intro recoveryEnd recoveredMemory recoveredPos recoveryPost
  change labelNodes J.n (start + J.m) + 1 ≤ recoveryEnd ∧
    recoveryEnd ≤ labelNodes J.n (start + J.m) + 6 * J.m + 1 ∧
    recoveredMemory (recoveryEnd - 1) = labelLabels (start + J.m) ∧
    SignedTableAt recoveredMemory (recoveredMemory (recoveryEnd - 1)) (labels N flow solver coins) ∧
    ListAt recoveredMemory start X.values ∧ ZeroFrom recoveredMemory recoveryEnd ∧
    (∀ address < heap, recoveredMemory address = mem address) at recoveryPost
  obtain ⟨lower, upper, pointer, table, vector, fresh, frame⟩ := recoveryPost
  have positive : 0 < recoveryEnd := by omega
  have recoveryWord : recoveryEnd < 2 ^ w := by omega
  have heapBeforeEnd : heap ≤ recoveryEnd := by dsimp only [labelNodes] at lower; omega
  have tableBefore : recoveredMemory (recoveryEnd - 1) + 2 * N.toInstance.n ≤ recoveryEnd := by
    rw [pointer]
    change start + J.m + 2 + 2 * N.toInstance.n ≤ recoveryEnd
    change start + J.m + 3 + 5 * (N.toInstance.n + 1) + 1 ≤ recoveryEnd at lower
    omega
  have queryAt' : ListAt recoveredMemory queryArray (ExecutablePriceArray.inputWords queries) :=
    queryAt.of_agree_below queryBefore frame
  have stored' : ∀ q ∈ queries, q.StoredBelow recoveredMemory recoveryEnd := by
    intro q member
    have old := stored q member
    exact ⟨(frame q.rentalCell old.2.2.1).trans old.1,
      (frame q.openingCell old.2.2.2).trans old.2.1,
      old.2.2.1.trans_le heapBeforeEnd, old.2.2.2.trans_le heapBeforeEnd⟩
  refine runs_seq_call_le priceCall (vs := [queryArray, queries.length, recoveryEnd, M, recoveryEnd])
    (by eval_expr) (by wram_words)
    ⟨queryArray, recoveryEnd, recoveryEnd, rfl, queryAt', by omega, positive, le_rfl,
      table, tableBefore, stored', fits, by omega, by omega⟩ ?_
  intro returned finalMemory finalPos pricePost
  change returned = recoveryEnd + queries.length ∧
    ListAt finalMemory recoveryEnd (ExecutablePriceArray.outputWords M (labels N flow solver coins) queries) ∧
    (∀ address, address < recoveryEnd ∨ recoveryEnd + queries.length ≤ address →
      finalMemory address = recoveredMemory address) at pricePost
  obtain ⟨returned_eq, pricesAt, priceFrame⟩ := pricePost
  have returnedWord : returned < 2 ^ w := by omega
  have trailer := priceFrame (recoveryEnd - 1) (Or.inl (by omega))
  have table' : SignedTableAt finalMemory (finalMemory (recoveryEnd - 1)) (labels N flow solver coins) := by
    rw [trailer]
    exact table.of_agree_below tableBefore (fun address below => priceFrame address (Or.inl below))
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨returnedWord, recoveryEnd, returned_eq, positive, pricesAt, table', ?_, ?_⟩
    · intro address after
      change returned ≤ address at after
      change finalMemory address = 0
      rw [priceFrame address (Or.inr (by omega))]
      exact fresh address (by omega)
    · intro address below
      change address < heap at below
      exact (priceFrame address (Or.inl (by omega))).trans (frame address below)
  · simp only [contract, ExecutableResidualOutput.contract, ExecutablePriceArray.contract,
      Expr.size_reg, argsSize_cons, argsSize_nil]
    omega

theorem program_meetsContract (w C M : ℕ) (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ)))
    (queries : List (ExecutablePriceArray.Query N.toInstance.n)) :
    MeetsContract w (program solver) 0 (contract N flow solver coins w C M queries) :=
  meetsContract N flow solver coins (hasAt_self (module solver 0)) zeroLower feasible C M queries

end BuyAtBulkTight.Solver.ExecutableResidualPrices

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

open WordRAM MinCostFlow.Scaling.Machine

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance residualPricesDecEq : DecidableEq V := Classical.decEq _
local instance residualPricesDecRel : DecidableRel G.Adj := Classical.decRel _

/-- The same program produces all prices of the same actual two-call
result, using the trailer pointer written by its recovery execution. -/
theorem residual_prices_contract (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t)
    (rentalCell openingCell : V → ℕ) (vertices : List V) (nonnegative : ∀ v ∈ vertices, 0 ≤ rental v)
    (calls w C : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let N := splitNetwork G M x buying rental s t
    let qs := ExecutableResultPrices.queries G M x buying rental s t rentalCell openingCell vertices
    let certified := ExecutableResidualPrices.contract N result.first.flow solver coins w C M qs
    MeetsContract w (ExecutableResidualPrices.program solver) 0
      { pre := certified.pre
        post := fun args mem returned mem' => ∃ priceStart,
          returned = priceStart + vertices.length ∧ 0 < priceStart ∧
          ListAt mem' priceStart (vertices.map (fun v => (result.price v).toNat)) ∧
          SignedTableAt mem' (mem' (priceStart - 1)) (ExecutableResultPrices.labels result) ∧
          ZeroFrom mem' returned ∧ ∀ address < args.getD 5 0, mem' address = mem address
        cost := certified.cost } := by
  dsimp only
  let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
  let N := splitNetwork G M x buying rental s t
  let raw := fun a => (result.first.flow a : ℝ)
  let qs := ExecutableResultPrices.queries G M x buying rental s t rentalCell openingCell vertices
  have original := ExecutableResidualPrices.program_meetsContract N result.first.flow solver coins w C M
    (fun _ => rfl) result.first.optimal.1 qs
  have sameRouting := runWithState_routing_eq G solver coins hM x hx grid buying rental path calls
  have sameLabels : ExecutableResidualPrices.labels N result.first.flow solver coins =
      ExecutableResultPrices.labels result := by
    change result.second = ExecutableRecoveredArrayLabels.routingResult solver coins N raw at sameRouting
    funext u
    change N.recoveredPotential raw (ExecutableRecoveredArrayLabels.routingResult solver coins N raw).flow (N.vertexEquiv.symm u) =
      N.recoveredPotential raw result.second.flow (N.vertexEquiv.symm u)
    rw [sameRouting]
  have samePrices := ExecutableResultPrices.output_words result rentalCell openingCell vertices nonnegative
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := original args mem pos hostCoins words pre
  obtain ⟨_, post⟩ := post
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, bound⟩
  change ∃ priceStart, outcome.value = priceStart + qs.length ∧ 0 < priceStart ∧
    ListAt finalState.mem priceStart (ExecutablePriceArray.outputWords M
      (ExecutableResidualPrices.labels N result.first.flow solver coins) qs) ∧
    SignedTableAt finalState.mem (finalState.mem (priceStart - 1))
      (ExecutableResidualPrices.labels N result.first.flow solver coins) ∧
    ZeroFrom finalState.mem outcome.value ∧ ∀ address < args.getD 5 0, finalState.mem address = mem address at post
  rw [sameLabels, samePrices] at post
  simpa only [qs, ExecutableResultPrices.queries, List.length_map] using post

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.ExecutableResidualPrices.meetsContract
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.residual_prices_contract
