import BuyAtBulkTight.Solver.ExecutableFirstInputLayout
import BuyAtBulkTight.Solver.ExecutableCanonicalInput

set_option autoImplicit false

/-!
# Constructing the exact first canonical MCF input and its descriptor

Starting with the retained original graph records, this fixed program
computes the perturbation, writes the source/sink demands, computes the
canonical limb width and encodes the complete first instance. After the
temporary field records have been consumed, their first three cells are
reused for an observable descriptor: input pointer, input length, and
limb base. The returned value is the first free address after that input.
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace BuyAtBulkTight.Solver.ExecutableFirstCanonicalInput

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine ExecutableInputLayout
open ExecutableFirstInputLayout

/-- Arguments `[originalGraph, source, target, M, U, heap]`. -/
def body (recordsCall encoderCall : ℕ) : Stmt :=
  .assign 6 (.load (.reg 0)) ;;
  .assign 7 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .assign 8 (.bin .add (.bin .add (.const 2) (.bin .mul (.const 5) (.reg 7))) (.reg 6)) ;;
  .call 9 recordsCall [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5] ;;
  .call 10 encoderCall [.reg 5, .reg 8, .reg 9] ;;
  .assign 11 (.load (.reg 9)) ;;
  .assign 12 (.bin .shiftLeft (.const 1) (.reg 11)) ;;
  .store (.reg 5) (.reg 9) ;;
  .store (.bin .add (.reg 5) (.const 1)) (.bin .sub (.reg 10) (.reg 9)) ;;
  .store (.bin .add (.reg 5) (.const 2)) (.reg 12) ;;
  .ret (.reg 10)

def encoderBase (b : ℕ) : ℕ := b + 1 + (ExecutableFirstRecordBuilder.module (b + 1)).length

def module (b : ℕ) : List Stmt :=
  body (b + 1) (encoderBase b) ::
    (ExecutableFirstRecordBuilder.module (b + 1) ++ ExecutableCanonicalInput.module (encoderBase b))

def program : Program := ⟨module 0⟩

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)
  (U M : ℕ) (source target : V)

def recordWords : List ℕ := ExecutableFirstRecordBuilder.recordWords N.toInstance.n
  (N.vertexEquiv source).val (N.vertexEquiv target).val M U (originalArcs N)

def inputStart (heap : ℕ) : ℕ := heap + (recordWords N U M source target).length

def contract (w : ℕ) : Contract where
  pre args mem := ∃ graph heap,
    args = [graph, (N.vertexEquiv source).val, (N.vertexEquiv target).val, M, U, heap] ∧
    (ExecutableFirstRecordBuilder.contract w N.toInstance.n
      (N.vertexEquiv source).val (N.vertexEquiv target).val M U (originalArcs N)).pre args mem ∧
    inputStart N U M source target heap + (N.perturbed U).toInstance.encode.length < 2 ^ w ∧
    (N.perturbed U).toInstance.bitLength < 2 ^ w ∧
    2 ^ (N.perturbed U).toInstance.limbWidth < 2 ^ w ∧
    (∀ token ∈ instanceTokens (N.perturbed U).toInstance, token.value.natAbs < 2 ^ w) ∧
    ZeroFrom mem heap
  post args mem returned mem' :=
    returned = inputStart N U M source target (args.getD 5 0) + (N.perturbed U).toInstance.encode.length ∧
    mem' (args.getD 5 0) = inputStart N U M source target (args.getD 5 0) ∧
    mem' (args.getD 5 0 + 1) = (N.perturbed U).toInstance.encode.length ∧
    mem' (args.getD 5 0 + 2) = MinCostFlow.Num.base (N.perturbed U).toInstance.limbWidth ∧
    ListAt mem' (mem' (args.getD 5 0)) (N.perturbed U).toInstance.encode ∧
    ZeroFrom mem' returned ∧ ∀ address < args.getD 5 0, mem' address = mem address
  cost _ _ := (ExecutableFirstRecordBuilder.contract w N.toInstance.n
      (N.vertexEquiv source).val (N.vertexEquiv target).val M U (originalArcs N)).cost [] (fun _ => 0) +
    ExecutableCanonicalInput.instructionBound (N.perturbed U).toInstance + 150

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (positive : 0 < M)
    (zeroLower : ∀ a, N.lower a = 0) (nonnegativeUpper : ∀ a, 0 ≤ N.upper a)
    (requestDemands : ∀ v, N.demand v =
      if v = source then (M : ℤ) else if v = target then -(M : ℤ) else 0) :
    MeetsContract w host b (contract N U M source target w) := by
  let I := (N.perturbed U).toInstance
  let arcs := originalArcs N
  let fields := recordWords N U M source target
  have recordsCall := ExecutableFirstRecordBuilder.meetsContract (w := w)
    (hasAt_append_left (hasAt_tail installed)) N.toInstance.n
    (N.vertexEquiv source).val (N.vertexEquiv target).val M U arcs positive
  have sameRecords : records (instanceTokens I) = fields :=
    ExecutableFirstInputLayout.record_words N U M source target zeroLower nonnegativeUpper requestDemands
  have fieldsLength : fields.length = 6 + 15 * arcs.length + 3 * N.toInstance.n :=
    ExecutableFirstRecordBuilder.recordWords_length _ _ _ _ _ _
  have tokenCount : (instanceTokens I).length = 2 + 5 * arcs.length + N.toInstance.n := by
    rw [instance_tokens_length]
    have count : I.m = arcs.length := by
      change (N.perturbed U).toInstance.m = (originalArcs N).length
      rw [originalArcs_length]
      simp only [FiniteNetwork.toInstance_m]
    have demands : I.demand.length = N.toInstance.n := by
      simp only [I, FiniteNetwork.toInstance, List.length_ofFn]
    rw [count, demands]
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨graph, heap, rfl, builderPre, space, bitWord, baseWord, tokenWords, fresh⟩ := pre
  let start := heap + fields.length
  change start + I.encode.length < 2 ^ w at space
  change I.bitLength < 2 ^ w at bitWord
  change 2 ^ I.limbWidth < 2 ^ w at baseWord
  change ∀ token ∈ instanceTokens I, token.value.natAbs < 2 ^ w at tokenWords
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have sourceWord : (N.vertexEquiv source).val < 2 ^ w := words _ (by simp)
  have targetWord : (N.vertexEquiv target).val < 2 ^ w := words _ (by simp)
  have MWord : M < 2 ^ w := words M (by simp)
  have UWord : U < 2 ^ w := words U (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have builderInfo := builderPre
  obtain ⟨graph', heap', arguments, graphAt, graphBefore, recordSpace, graphWords,
    nonnegative, multiplierWord, costsWord⟩ := builderInfo
  have names : graph' = graph ∧ heap' = heap := by
    simpa only [List.cons.injEq, and_true, true_and] using arguments.symm
  rcases names with ⟨graph_eq, heap_eq⟩
  subst graph'
  subst heap'
  change ListAt mem graph (ExecutableFirstRecordBuilder.inputWords N.toInstance.n arcs) at graphAt
  change graph + (ExecutableFirstRecordBuilder.inputWords N.toInstance.n arcs).length ≤ heap at graphBefore
  change ∀ value ∈ ExecutableFirstRecordBuilder.inputWords N.toInstance.n arcs, value < 2 ^ w at graphWords
  have smallWords : 5 < 2 ^ w := by dsimp only [start] at space; omega
  have oneWord : 1 < 2 ^ w := by omega
  have wordNonzero : w ≠ 0 := by
    intro zero
    rw [zero] at oneWord
    norm_num at oneWord
  have twoWord : 2 < 2 ^ w := by omega
  have nWord : N.toInstance.n < 2 ^ w := graphWords _ (by simp [ExecutableFirstRecordBuilder.inputWords])
  have mWord : arcs.length < 2 ^ w := graphWords _ (by simp [ExecutableFirstRecordBuilder.inputWords])
  have graphLength := ExecutableFirstRecordBuilder.inputWords_length N.toInstance.n arcs
  have graphHeaderWord : graph + 1 < 2 ^ w := by omega
  have fiveArcsWord : 5 * arcs.length < 2 ^ w := by dsimp only [start] at space; omega
  have twoFiveArcsWord : 2 + 5 * arcs.length < 2 ^ w := by dsimp only [start] at space; omega
  have fieldsCountWord : 2 + 5 * arcs.length + N.toInstance.n < 2 ^ w := by dsimp only [start] at space; omega
  have tokenCountWord : (instanceTokens I).length < 2 ^ w := by rw [tokenCount]; exact fieldsCountWord
  have startWord : start < 2 ^ w := by omega
  have startAfter : heap + 2 < start := by dsimp only [start]; omega
  have descriptor1Word : heap + 1 < 2 ^ w := by omega
  have descriptor2Word : heap + 2 < 2 ^ w := by omega
  have encodeLengthWord : I.encode.length < 2 ^ w := by omega
  have widthWord : I.limbWidth < 2 ^ w := Nat.lt_trans Nat.lt_two_pow_self baseWord
  have shiftedWord : 1 <<< I.limbWidth < 2 ^ w := by simpa only [Nat.shiftLeft_eq, Nat.one_mul] using baseWord
  obtain ⟨nAt, rest⟩ := listAt_cons.mp graphAt
  obtain ⟨mAt, _⟩ := listAt_cons.mp rest
  have encoderCall := ExecutableCanonicalInput.meetsContract (by omega : 3 < 2 ^ w)
    (hasAt_append_right (hasAt_tail installed)) I
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := N.toInstance.n) (by eval_expr) ?_
  refine runs_seq_assign_le (v := arcs.length) (by eval_expr) ?_
  refine runs_seq_assign_le (v := (instanceTokens I).length) (by rw [tokenCount]; eval_expr) ?_
  refine runs_seq_call_le recordsCall
    (vs := [graph, (N.vertexEquiv source).val, (N.vertexEquiv target).val, M, U, heap])
    (by eval_expr) (by wram_words) builderPre ?_
  intro recordsEnd recordMemory recordPos recordPost
  change recordsEnd = start ∧ ListAt recordMemory heap fields ∧
    (∀ address, address < heap ∨ start ≤ address → recordMemory address = mem address) at recordPost
  obtain ⟨recordsEnd_eq, recordsAt, recordFrame⟩ := recordPost
  subst recordsEnd
  refine runs_seq_call_le encoderCall (vs := [heap, (instanceTokens I).length, start])
    (by eval_expr) (by wram_words)
    ⟨heap, start, rfl, by rw [sameRecords]; exact recordsAt,
      by rw [sameRecords], space, bitWord, baseWord, tokenWords⟩ ?_
  intro returned encodedMemory encodedPos encodedPost
  change returned = start + I.encode.length ∧ ListAt encodedMemory start I.encode ∧
    (∀ address, address < start ∨ start + I.encode.length ≤ address →
      encodedMemory address = recordMemory address) at encodedPost
  obtain ⟨returned_eq, encodedAt, encodedFrame⟩ := encodedPost
  have returnedWord : returned < 2 ^ w := by omega
  have header := encodedAt
  obtain ⟨widthAt, _⟩ := listAt_cons.mp header
  refine runs_seq_assign_le (v := I.limbWidth) (by eval_expr) ?_
  refine runs_seq_assign_le (v := MinCostFlow.Num.base I.limbWidth)
    (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, MinCostFlow.Num.base,
      Nat.shiftLeft_eq, Nat.one_mul, baseWord, wordNonzero]) ?_
  refine runs_seq_store_le (x := heap) (v := start) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := heap + 1) (v := I.encode.length)
    (by eval_expr) (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, returned_eq, encodeLengthWord]) ?_
  refine runs_seq_store_le (x := heap + 2) (v := MinCostFlow.Num.base I.limbWidth)
    (by eval_expr) (by eval_expr) ?_
  let finalMemory := Function.update
    (Function.update (Function.update encodedMemory heap start) (heap + 1) I.encode.length)
    (heap + 2) (MinCostFlow.Num.base I.limbWidth)
  have pointer : finalMemory heap = start := by simp [finalMemory, Function.update]
  have lengthAt : finalMemory (heap + 1) = I.encode.length := by simp [finalMemory, Function.update]
  have baseAt : finalMemory (heap + 2) = MinCostFlow.Num.base I.limbWidth := by simp [finalMemory]
  have finalAt : ListAt finalMemory (finalMemory heap) I.encode := by
    rw [pointer]
    exact ((encodedAt.update_lt (by omega : heap < start)).update_lt
      (by omega : heap + 1 < start)).update_lt startAfter
  have storeFrame : ∀ address, address < heap ∨ heap + 3 ≤ address → finalMemory address = encodedMemory address := by
    intro address outside
    dsimp only [finalMemory]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨returned_eq, pointer, lengthAt, baseAt, finalAt, ?_, ?_⟩
    · intro address after
      change returned ≤ address at after
      change finalMemory address = 0
      rw [storeFrame address (Or.inr (by omega)), encodedFrame address (Or.inr (by omega)),
        recordFrame address (Or.inr (by omega))]
      exact fresh address (by omega)
    · intro address below
      change address < heap at below
      change finalMemory address = mem address
      rw [storeFrame address (Or.inl below), encodedFrame address (Or.inl (by omega)),
        recordFrame address (Or.inl below)]
  · simp only [contract, ExecutableFirstRecordBuilder.contract, ExecutableCanonicalInput.contract,
      Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil,
      I, arcs]
    omega

theorem program_meetsContract (w : ℕ) (positive : 0 < M)
    (zeroLower : ∀ a, N.lower a = 0) (nonnegativeUpper : ∀ a, 0 ≤ N.upper a)
    (requestDemands : ∀ v, N.demand v =
      if v = source then (M : ℤ) else if v = target then -(M : ℤ) else 0) :
    MeetsContract w program 0 (contract N U M source target w) :=
  meetsContract N U M source target (hasAt_self (module 0)) positive zeroLower nonnegativeUpper requestDemands

end BuyAtBulkTight.Solver.ExecutableFirstCanonicalInput

#print axioms BuyAtBulkTight.Solver.ExecutableFirstCanonicalInput.meetsContract
