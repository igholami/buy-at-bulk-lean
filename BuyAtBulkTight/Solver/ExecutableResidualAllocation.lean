import BuyAtBulkTight.Solver.ExecutableResidualPrices

set_option autoImplicit false

/-! The existing fixed procedure with its actual return-address bounds
retained in the postcondition. This refinement enables a subsequent pass
to allocate after the returned array while preserving the same execution. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableResidualPrices

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableMinCostFlow ExecutableRecoveredArrayLabels ExecutableRecordRecovery

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (flow : A → ℤ)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

def allocationBound (count heap : ℕ) : ℕ :=
  let raw := fun a => (flow a : ℝ)
  let J := N.recoveryGraph raw
  let X := execution solver coins N raw
  labelNodes J.n (X.outputBase (ExecutableResidualOutput.inputEnd N flow heap) + J.m) + 6 * J.m + 1 + count

def allocatedContract (w C M : ℕ) (queries : List (ExecutablePriceArray.Query N.toInstance.n)) : Contract where
  pre := (contract N flow solver coins w C M queries).pre
  post args mem returned mem' := (contract N flow solver coins w C M queries).post args mem returned mem' ∧
    args.getD 5 0 ≤ returned ∧ returned ≤ allocationBound N flow solver coins queries.length (args.getD 5 0)
  cost := (contract N flow solver coins w C M queries).cost

theorem allocated_meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (C M : ℕ)
    (queries : List (ExecutablePriceArray.Query N.toInstance.n)) :
    MeetsContract w host b (allocatedContract N flow solver coins w C M queries) := by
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
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨returnedWord, recoveryEnd, returned_eq, positive, pricesAt, table', ?_, ?_⟩
      · intro address after
        change returned ≤ address at after
        change finalMemory address = 0
        rw [priceFrame address (Or.inr (by omega))]
        exact fresh address (by omega)
      · intro address below
        change address < heap at below
        exact (priceFrame address (Or.inl (by omega))).trans (frame address below)
    · change heap ≤ returned
      omega
    · change returned ≤ labelNodes J.n (start + J.m) + 6 * J.m + 1 + queries.length
      omega
  · simp only [allocatedContract, contract, ExecutableResidualOutput.contract, ExecutablePriceArray.contract,
      Expr.size_reg, argsSize_cons, argsSize_nil]
    omega


end BuyAtBulkTight.Solver.ExecutableResidualPrices

#print axioms BuyAtBulkTight.Solver.ExecutableResidualPrices.allocated_meetsContract
