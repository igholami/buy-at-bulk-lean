import BuyAtBulkTight.Solver.ExecutableGraphRecovery

set_option autoImplicit false

/-!
# Recovery with an actual observable label-table pointer

The entry constructs the native records and canonical input, decodes the
same MCF output and traverses that array. It retains the array-end register
across the traversal and writes the label-table pointer in one fresh trailer
cell. The returned heap is one past that cell. Later price procedures can
load the pointer from returned-1; they do not need a semantic address oracle.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableRecoveryOutput

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableInputLayout ExecutableGraphRecords ExecutableRecoveryFields
open ExecutableRecoveredArrayLabels ExecutableMinCostFlow ExecutableRecordRecovery

/-- Arguments `[graph, heap]`. -/
def body (builder encoder arrayCall labels : ℕ) : Stmt :=
  .assign 2 (.load (.reg 0)) ;;
  .assign 3 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .call 4 builder [.reg 0, .reg 1] ;;
  .call 5 encoder [.reg 1,
    .bin .add (.bin .add (.const 2) (.bin .mul (.const 5) (.reg 3))) (.reg 2), .reg 4] ;;
  .assign 6 (.load (.reg 4)) ;;
  .call 7 arrayCall [.reg 4, .bin .sub (.reg 5) (.reg 4), .reg 5, .reg 3,
    .bin .shiftLeft (.const 1) (.reg 6)] ;;
  .call 8 labels [.reg 0, .bin .sub (.reg 7) (.reg 3),
    .bin .sub (.reg 2) (.const 1), .reg 7] ;;
  .store (.reg 8) (.bin .add (.reg 7) (.const 2)) ;;
  .ret (.bin .add (.reg 8) (.const 1))

def encoderBase (b : ℕ) : ℕ := b + 1 + (ExecutableRecoveryRecordBuilder.module (b + 1)).length

def arrayBase (b : ℕ) : ℕ := encoderBase b + (ExecutableCanonicalInput.module (encoderBase b)).length

def labelsBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  arrayBase b + (ExecutableMinCostFlowArray.module solver (arrayBase b)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (encoderBase b) (arrayBase b) (labelsBase solver b) ::
    (ExecutableRecoveryRecordBuilder.module (b + 1) ++
      (ExecutableCanonicalInput.module (encoderBase b) ++
        (ExecutableMinCostFlowArray.module solver (arrayBase b) ++
          propagateLabelsModule (labelsBase solver b))))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (f : A → ℝ)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

def contract (w C : ℕ) : Contract where
  pre args mem := (ExecutableGraphRecovery.contract N f solver coins w C).pre args mem ∧
    (execution solver coins N f).guestEnd
      (args.getD 1 0 + (ExecutableRecoveryRecordBuilder.recordWords N f).length + (inputInstance N f).encode.length) +
      outputBound N f + (N.recoveryGraph f).m + 5 + 5 * (N.recoveryGraph f).n +
        6 * (N.recoveryGraph f).m + 1 < 2 ^ w
  post args mem returned mem' :=
    let start := (execution solver coins N f).outputBase
      (args.getD 1 0 + (ExecutableRecoveryRecordBuilder.recordWords N f).length + (inputInstance N f).encode.length)
    labelNodes (N.recoveryGraph f).n (start + (N.recoveryGraph f).m) + 1 ≤ returned ∧
    returned ≤ labelNodes (N.recoveryGraph f).n (start + (N.recoveryGraph f).m) + 6 * (N.recoveryGraph f).m + 1 ∧
    mem' (returned - 1) = labelLabels (start + (N.recoveryGraph f).m) ∧
    SignedTableAt mem' (mem' (returned - 1))
      (fun v : Fin N.toInstance.n =>
        N.recoveredPotential f (routingResult solver coins N f).flow (N.vertexEquiv.symm v)) ∧
    ListAt mem' start (execution solver coins N f).values ∧ ZeroFrom mem' returned ∧
    ∀ address < args.getD 1 0, mem' address = mem address
  cost _ _ := (ExecutableGraphRecovery.contract N f solver coins w C).cost [] (fun _ => 0) + 150

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (C : ℕ) :
    MeetsContract w host b (contract N f solver coins w C) := by
  have builderInstalled := hasAt_append_left (hasAt_tail installed)
  have tail1 := hasAt_append_right (hasAt_tail installed)
  have encoderInstalled := hasAt_append_left tail1
  have tail2 := hasAt_append_right tail1
  have arrayInstalled := hasAt_append_left tail2
  have labelsInstalled := hasAt_append_right tail2
  have builderCall := ExecutableRecoveryRecordBuilder.meetsContract N f (w := w) builderInstalled
  let J := N.recoveryGraph f
  let I := inputInstance N f
  let R := ExecutableRecoveryRecordBuilder.recordWords N f
  let X := execution solver coins N f
  let routing := routingResult solver coins N f
  have arrayCall := ExecutableEncodedArrayCall.meetsContract X (w := w) arrayInstalled
    (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) (outputBound N f) (output_length_le solver coins N f)
  have labelsCall := propagateLabels_meetsContract (w := w) labelsInstalled C J routing.flow (Fin.last N.toInstance.n)
  have count := ExecutableGraphRecovery.field_count N f
  change (instanceTokens I).length = 2 + 5 * J.m + J.n at count
  have recordLength : R.length = 3 * (instanceTokens I).length := records_length _
  have oldCount : J.n - 1 = N.toInstance.n := Nat.add_sub_cancel _ _
  have valuesLength : X.values.length = J.m := List.length_ofFn
  have outputLength : X.output.length ≤ outputBound N f := output_length_le solver coins N f
  have values_eq : X.values = List.ofFn (fun e => (routing.flow e).toNat) := rfl
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨originalPre, trailerSpace⟩ := pre
  obtain ⟨graph, heap, rfl, graphAt, before, zero, graphWords, inputSpace,
    bitWord, baseWord, costs, labelBudget, simulatorBudget, space, smallWords⟩ := originalPre
  change ListAt mem graph J.solverWords at graphAt
  change graph + J.solverWords.length ≤ heap at before
  change ∀ value ∈ J.solverWords, value < 2 ^ w at graphWords
  change heap + R.length + I.encode.length < 2 ^ w at inputSpace
  change 2 ^ I.limbWidth < 2 ^ w at baseWord
  change X.guestEnd (heap + R.length + I.encode.length) + outputBound N f + J.m + 5 +
    5 * J.n + 6 * J.m + 1 < 2 ^ w at trailerSpace
  have encoderCall := ExecutableCanonicalInput.meetsContract (by omega : 3 < 2 ^ w) encoderInstalled I
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have vertexWord : J.n < 2 ^ w := graphWords J.n (by rw [solverWords_eq]; simp)
  have arcWord : J.m < 2 ^ w := graphWords J.m (by rw [solverWords_eq]; simp)
  have graphHeadWord : graph + 1 < 2 ^ w := by have length := J.solverWords_length; omega
  have countWord : (instanceTokens I).length < 2 ^ w := by omega
  have countExprWord : 2 + 5 * J.m + J.n < 2 ^ w := by omega
  have fiveArcWord : 5 * J.m < 2 ^ w := by omega
  have countPartialWord : 2 + 5 * J.m < 2 ^ w := by omega
  have recordEndWord : heap + R.length < 2 ^ w := by omega
  have oldWord : N.toInstance.n < 2 ^ w := by change N.toInstance.n + 1 < 2 ^ w at vertexWord; omega
  have oldCardWord : Fintype.card V < 2 ^ w := oldWord
  have tokenWords := ExecutableGraphRecovery.token_values_fit N f (by omega : 1 < 2 ^ w) graphWords
  have inputLengthWord : I.encode.length < 2 ^ w := by omega
  have widthWord : I.limbWidth < 2 ^ w := Nat.lt_two_pow_self.trans baseWord
  have shiftedWord : 1 <<< I.limbWidth < 2 ^ w := by simpa only [Nat.shiftLeft_eq, Nat.one_mul] using baseWord
  have valuesFit : ∀ value ∈ X.values, value < 2 ^ w := by
    apply ExecutableFinMinCostFlow.array_values_fit solver (N.recoveryNetwork f) coins
      (recoverySeed N f) (fun _ => rfl) J.n
    · intro e
      change (((N.recoveryGraph f).capacity e : ℤ).natAbs) ≤ N.toInstance.n + 1
      simpa only [Int.natAbs_natCast, FiniteNetwork.toInstance_n] using (N.recoveryGraph_bounds f).2.2 e
    · exact vertexWord
  have flowFits : ∀ e, 0 ≤ routing.flow e ∧ (routing.flow e).toNat < 2 ^ w := by
    intro e
    exact ⟨ExecutableOutputFlow.result_nonnegative (N.recoveryNetwork f) routing (fun _ => rfl) e,
      valuesFit _ (by rw [values_eq]; exact List.mem_ofFn.mpr ⟨e, rfl⟩)⟩
  have headers := graphAt
  rw [solverWords_eq] at headers
  obtain ⟨verticesAt, rest⟩ := listAt_cons.mp headers
  obtain ⟨arcsAt, _⟩ := listAt_cons.mp rest
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := J.n) (by eval_expr) ?_
  refine runs_seq_assign_le (v := J.m) (by eval_expr) ?_
  refine runs_seq_call_le builderCall (vs := [graph, heap]) (by eval_expr) (by wram_words)
    ⟨graph, heap, rfl, graphAt, before, recordEndWord, graphWords, by omega⟩ ?_
  intro recordEnd recordMemory recordPos recordPost
  change recordEnd = heap + R.length ∧ ListAt recordMemory heap R ∧
    (∀ address, address < heap ∨ heap + R.length ≤ address → recordMemory address = mem address) at recordPost
  obtain ⟨recordEnd_eq, recordsAt, recordFrame⟩ := recordPost
  subst recordEnd
  have graphAfterRecords : ListAt recordMemory graph J.solverWords :=
    graphAt.of_agree_below before (fun address below => recordFrame address (Or.inl below))
  refine runs_seq_call_le encoderCall (vs := [heap, (instanceTokens I).length, heap + R.length])
    (by rw [count]; eval_expr) (by wram_words)
    ⟨heap, heap + R.length, rfl, recordsAt, le_rfl, inputSpace, bitWord, baseWord, tokenWords⟩ ?_
  intro inputEnd encodedMemory encodedPos encodedPost
  change inputEnd = heap + R.length + I.encode.length ∧ ListAt encodedMemory (heap + R.length) I.encode ∧
    (∀ address, address < heap + R.length ∨ heap + R.length + I.encode.length ≤ address →
      encodedMemory address = recordMemory address) at encodedPost
  obtain ⟨inputEnd_eq, encodedAt, encoderFrame⟩ := encodedPost
  subst inputEnd
  have widthAt : encodedMemory (heap + R.length) = I.limbWidth := (listAt_cons.mp encodedAt).1
  have graphAfterEncoding : ListAt encodedMemory graph J.solverWords :=
    graphAfterRecords.of_agree_below (by omega) (fun address below => encoderFrame address (Or.inl below))
  have encodedZero : ZeroFrom encodedMemory (heap + R.length + I.encode.length) := by
    intro address after
    rw [encoderFrame address (Or.inr after), recordFrame address (Or.inr (by omega))]
    exact zero address (by omega)
  refine runs_seq_assign_le (v := I.limbWidth) (by eval_expr) ?_
  refine runs_seq_call_le arrayCall
    (vs := [heap + R.length, I.encode.length, heap + R.length + I.encode.length, J.m, 2 ^ I.limbWidth])
    (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, Nat.shiftLeft_eq,
      baseWord, inputLengthWord, widthWord, show 1 < 2 ^ w by omega]) (by wram_words) ?_ ?_
  · refine ⟨heap + R.length, heap + R.length + I.encode.length, ?_, encodedAt, le_rfl,
      encodedZero, simulatorBudget, ?_, valuesFit, baseWord, by omega⟩
    · change [heap + R.length, I.encode.length, heap + R.length + I.encode.length, J.m, 2 ^ I.limbWidth] =
        [heap + R.length, I.encode.length, heap + R.length + I.encode.length, X.values.length, 2 ^ I.limbWidth]
      rw [valuesLength]
    · rw [valuesLength]
      change X.guestEnd (heap + R.length + I.encode.length) + outputBound N f + J.m < 2 ^ w
      omega
  · intro arrayEnd arrayMemory arrayPos arrayPost
    change arrayEnd = X.outputBase (heap + R.length + I.encode.length) + X.values.length ∧
      ListAt arrayMemory (X.outputBase (heap + R.length + I.encode.length)) X.values ∧
      (∀ address < heap + R.length + I.encode.length, arrayMemory address = encodedMemory address) ∧
      ZeroFrom arrayMemory arrayEnd at arrayPost
    rw [valuesLength] at arrayPost
    obtain ⟨arrayEnd_eq, arrayAt, arrayFrame, arrayZero⟩ := arrayPost
    subst arrayEnd
    let start := X.outputBase (heap + R.length + I.encode.length)
    have heapBeforeArray : heap + R.length + I.encode.length ≤ start := by
      change heap + R.length + I.encode.length ≤
        heap + R.length + I.encode.length + 1 + 2 ^ wordSize solver.wordConstant X.input + X.output.length
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have startWord : start < 2 ^ w := by
      dsimp only [start, ExecutableEncodedArrayCall.Execution.outputBase]
      omega
    have startWord' : X.outputBase (heap + R.length + I.encode.length) < 2 ^ w := startWord
    have arrayEndWord : start + J.m < 2 ^ w := by
      dsimp only [start, ExecutableEncodedArrayCall.Execution.outputBase]
      omega
    have graphAfterArray : ListAt arrayMemory graph J.solverWords :=
      graphAfterEncoding.of_agree_below (by omega) arrayFrame
    have flowAt : ListAt arrayMemory start (List.ofFn (fun e => (routing.flow e).toNat)) := by
      rw [← values_eq]
      exact arrayAt
    refine runs_seq_call_le labelsCall (vs := [graph, start, N.toInstance.n, start + J.m])
      (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, oldCount, oldCardWord,
        start, startWord', show 1 < 2 ^ w by omega]) (by wram_words) ?_ ?_
    · refine ⟨graph, start, start + J.m, rfl, graphAfterArray, flowAt, by omega, le_rfl,
        flowFits, N.recoveryGraph_costsBounded f C costs, labelBudget, arrayZero, ?_, smallWords⟩
      dsimp only [start, ExecutableEncodedArrayCall.Execution.outputBase]
      omega
    · intro labelEnd labelMemory labelPos labelsPost
      change labelNodes J.n (start + J.m) ≤ labelEnd ∧
        labelEnd ≤ labelNodes J.n (start + J.m) + 6 * J.m ∧
        LabelStateAt labelMemory (start + J.m) labelEnd (J.propagateLabels routing.flow (Fin.last N.toInstance.n)).1 ∧
        ZeroFrom labelMemory labelEnd ∧
        (∀ address < start + J.m, labelMemory address = arrayMemory address) at labelsPost
      obtain ⟨lower, upper, state, fresh, labelFrame⟩ := labelsPost
      have table := ExecutablePotentialRecovery.table_eq_recoveredPotential N f routing.flow state
      have labelEndWord : labelEnd < 2 ^ w := by
        dsimp only [labelNodes, start, ExecutableEncodedArrayCall.Execution.outputBase] at upper
        omega
      have returnedWord : labelEnd + 1 < 2 ^ w := by
        dsimp only [labelNodes, start, ExecutableEncodedArrayCall.Execution.outputBase] at upper
        omega
      have tableWord : labelLabels (start + J.m) < 2 ^ w := by
        dsimp only [labelNodes, labelLabels] at *
        omega
      refine runs_seq_store_le (x := labelEnd) (v := labelLabels (start + J.m))
        (by eval_expr) (by unfold labelLabels; eval_expr) ?_
      let finalMemory := Function.update labelMemory labelEnd (labelLabels (start + J.m))
      have storeFrame : ∀ address < labelEnd, finalMemory address = labelMemory address := by
        intro address below
        exact Function.update_of_ne (by omega) _ _
      have finalTable : SignedTableAt finalMemory (labelLabels (start + J.m))
          (fun v : Fin N.toInstance.n => N.recoveredPotential f routing.flow (N.vertexEquiv.symm v)) :=
        table.of_agree_below
          (by change start + J.m + 2 + 2 * N.toInstance.n ≤ labelEnd
              change start + J.m + 3 + 5 * (N.toInstance.n + 1) ≤ labelEnd at lower
              omega) storeFrame
      have finalArray : ListAt finalMemory start X.values := by
        apply (arrayAt.of_agree_below (by rw [valuesLength]) labelFrame).of_agree_below (h₀ := labelEnd)
        · rw [valuesLength]
          dsimp only [labelNodes] at lower
          omega
        · exact storeFrame
      refine runs_ret_le (v := labelEnd + 1) (by eval_expr) ?_ ?_
      · change labelNodes J.n (start + J.m) + 1 ≤ labelEnd + 1 ∧
          labelEnd + 1 ≤ labelNodes J.n (start + J.m) + 6 * J.m + 1 ∧
          finalMemory (labelEnd + 1 - 1) = labelLabels (start + J.m) ∧
          SignedTableAt finalMemory (finalMemory (labelEnd + 1 - 1))
            (fun v : Fin N.toInstance.n => N.recoveredPotential f routing.flow (N.vertexEquiv.symm v)) ∧
          ListAt finalMemory start X.values ∧ ZeroFrom finalMemory (labelEnd + 1) ∧
          ∀ address < heap, finalMemory address = mem address
        have pointer : finalMemory (labelEnd + 1 - 1) = labelLabels (start + J.m) := by
          simp only [Nat.add_sub_cancel, finalMemory, Function.update_self]
        refine ⟨by omega, by omega, pointer, by rw [pointer]; exact finalTable, finalArray, ?_, ?_⟩
        · intro address after
          dsimp only [finalMemory]
          rw [Function.update_of_ne (by omega)]
          exact fresh address (by omega)
        · intro address below
          rw [storeFrame address (by dsimp only [labelNodes] at lower; omega),
            labelFrame address (by omega), arrayFrame address (by omega),
            encoderFrame address (Or.inl (by omega)), recordFrame address (Or.inl below)]
      · have executionInput : X.input = I.encode := rfl
        simp only [contract, ExecutableGraphRecovery.contract, ExecutableRecoveryRecordBuilder.contract,
          ExecutableCanonicalInput.contract, ExecutableRecordRecovery.contract,
          ExecutableEncodedArrayCall.contract, propagateLabelsContract, valuesLength,
          Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil,
          I, J, executionInput, X]
        omega

theorem program_meetsContract (w C : ℕ) :
    MeetsContract w (program solver) 0 (contract N f solver coins w C) :=
  meetsContract N f solver coins (hasAt_self (module solver 0)) C

end BuyAtBulkTight.Solver.ExecutableRecoveryOutput

#print axioms BuyAtBulkTight.Solver.ExecutableRecoveryOutput.meetsContract
