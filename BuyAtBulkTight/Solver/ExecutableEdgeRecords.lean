import BuyAtBulkTight.Solver.ExecutableRecordStore

set_option autoImplicit false

/-!
# Constructing canonical field records from an actual arc record

The five input words are tail, head, upper capacity, cost sign and cost
magnitude. The machine loads those words, writes the exact five tagged
fields for a zero-lower-capacity edge, and preserves memory outside the
fifteen-word output block. No encoded field list is supplied as an input.
-/

namespace BuyAtBulkTight.Solver.ExecutableEdgeRecords

open WordRAM MinCostFlow.Scaling.Machine ExecutableInputLayout

/-- Arguments `[edgeRecord, output]`. -/
def body (storeRecord : ℕ) : Stmt :=
  .assign 2 (.load (.reg 0)) ;;
  .assign 3 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .assign 4 (.load (.bin .add (.reg 0) (.const 2))) ;;
  .assign 5 (.load (.bin .add (.reg 0) (.const 3))) ;;
  .assign 6 (.load (.bin .add (.reg 0) (.const 4))) ;;
  .call 7 storeRecord [.const 0, .const 0, .reg 2, .reg 1] ;;
  .call 8 storeRecord [.const 0, .const 0, .reg 3, .reg 7] ;;
  .call 9 storeRecord [.const 1, .const 0, .const 0, .reg 8] ;;
  .call 10 storeRecord [.const 1, .const 0, .reg 4, .reg 9] ;;
  .call 11 storeRecord [.const 1, .reg 5, .reg 6, .reg 10] ;;
  .ret (.reg 11)

def module (b : ℕ) : List Stmt := body (b + 1) :: ExecutableRecordStore.module

def edgeWords (tail head capacity : ℕ) (cost : ℤ) : List ℕ :=
  [tail, head, capacity, if cost < 0 then 1 else 0, cost.natAbs]

def edgeFields (tail head capacity : ℕ) (cost : ℤ) : List Token :=
  [.raw tail, .raw head, .integer 0, .integer capacity, .integer cost]

def contract (w tail head capacity : ℕ) (cost : ℤ) : Contract where
  pre args mem := ∃ input output, args = [input, output] ∧
    ListAt mem input (edgeWords tail head capacity cost) ∧ input + 5 ≤ output ∧
    output + 15 < 2 ^ w ∧ ∀ value ∈ edgeWords tail head capacity cost, value < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 1 0 + 15 ∧
    ListAt mem' (args.getD 1 0) (records (edgeFields tail head capacity cost)) ∧
    ∀ address, address < args.getD 1 0 ∨ args.getD 1 0 + 15 ≤ address → mem' address = mem address
  cost _ _ := 400

private theorem append_blocks {original before after : ℕ → ℕ} {output : ℕ}
    {previous block : List ℕ} (prefixAt : ListAt before output previous)
    (prefixFrame : ∀ address, address < output ∨ output + previous.length ≤ address →
      before address = original address)
    (blockAt : ListAt after (output + previous.length) block)
    (blockFrame : ∀ address, address < output + previous.length ∨
      output + previous.length + block.length ≤ address → after address = before address) :
    ListAt after output (previous ++ block) ∧
      ∀ address, address < output ∨ output + (previous ++ block).length ≤ address →
        after address = original address := by
  constructor
  · rw [listAt_append]
    exact ⟨prefixAt.of_agree_below le_rfl
      (fun address below => blockFrame address (Or.inl below)), blockAt⟩
  · intro address outside
    simp only [List.length_append] at outside
    exact (blockFrame address (by omega)).trans (prefixFrame address (by omega))

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (tail head capacity : ℕ) (cost : ℤ) :
    MeetsContract w host b (contract w tail head capacity cost) := by
  have storeInstalled : host.HasAt (b + 1) ExecutableRecordStore.module := hasAt_tail installed
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨input, output, rfl, inputAt, before, space, fieldsWord⟩ := pre
  have inputWord : input < 2 ^ w := words input (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have zeroWord : 0 < 2 ^ w := by omega
  have oneWord : 1 < 2 ^ w := by omega
  have twoWord : 2 < 2 ^ w := by omega
  have threeWord : 3 < 2 ^ w := by omega
  have fourWord : 4 < 2 ^ w := by omega
  have address1 : input + 1 < 2 ^ w := by omega
  have address2 : input + 2 < 2 ^ w := by omega
  have address3 : input + 3 < 2 ^ w := by omega
  have address4 : input + 4 < 2 ^ w := by omega
  have tailWord : tail < 2 ^ w := fieldsWord tail (by simp [edgeWords])
  have headWord : head < 2 ^ w := fieldsWord head (by simp [edgeWords])
  have capacityWord : capacity < 2 ^ w := fieldsWord capacity (by simp [edgeWords])
  let sign : ℕ := if cost < 0 then 1 else 0
  have capacityNotNegative : ¬ (capacity : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
  have signWord : sign < 2 ^ w := fieldsWord sign (by simp [edgeWords, sign])
  have magnitudeWord : cost.natAbs < 2 ^ w := fieldsWord cost.natAbs (by simp [edgeWords])
  obtain ⟨tailAt, rest⟩ := listAt_cons.mp inputAt
  obtain ⟨headAt, rest⟩ := listAt_cons.mp rest
  obtain ⟨capacityAt, rest⟩ := listAt_cons.mp rest
  obtain ⟨signAt, rest⟩ := listAt_cons.mp rest
  obtain ⟨magnitudeAt, _⟩ := listAt_cons.mp rest
  change mem (input + 1) = head at headAt
  have capacityAt' : mem (input + 2) = capacity := by simpa only [Nat.add_assoc] using capacityAt
  have signAt' : mem (input + 3) = sign := by simpa only [Nat.add_assoc] using signAt
  have magnitudeAt' : mem (input + 4) = cost.natAbs := by simpa only [Nat.add_assoc] using magnitudeAt
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := tail) (by eval_expr) ?_
  refine runs_seq_assign_le (v := head) (by eval_expr) ?_
  refine runs_seq_assign_le (v := capacity) (by eval_expr) ?_
  refine runs_seq_assign_le (v := sign) (by eval_expr) ?_
  refine runs_seq_assign_le (v := cost.natAbs) (by eval_expr) ?_
  have end0Word : output + 3 < 2 ^ w := by omega
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) storeInstalled 0 0 tail)
    (vs := [0, 0, tail, output]) (by eval_expr) (by wram_words)
    ⟨output, rfl, by omega⟩ ?_
  intro next0 memory0 position0 post0
  change next0 = output + 3 ∧ ListAt memory0 (output) [0, 0, tail] ∧
    (∀ address, address < output ∨ output + 3 ≤ address →
      memory0 address = mem address) at post0
  obtain ⟨next0_eq, block0, frame0⟩ := post0
  have next0_eq' : next0 = output + 3 := by omega
  clear next0_eq
  subst next0
  have end1Word : output + 6 < 2 ^ w := by omega
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) storeInstalled 0 0 head)
    (vs := [0, 0, head, output + 3]) (by eval_expr) (by wram_words)
    ⟨output + 3, rfl, by omega⟩ ?_
  intro next1 memory1 position1 post1
  change next1 = output + 3 + 3 ∧ ListAt memory1 (output + 3) [0, 0, head] ∧
    (∀ address, address < output + 3 ∨ output + 3 + 3 ≤ address →
      memory1 address = memory0 address) at post1
  obtain ⟨next1_eq, block1, frame1⟩ := post1
  have next1_eq' : next1 = output + 6 := by omega
  clear next1_eq
  subst next1
  have joined1 := append_blocks block0 frame0 block1 frame1
  have end2Word : output + 9 < 2 ^ w := by omega
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) storeInstalled 1 0 0)
    (vs := [1, 0, 0, output + 6]) (by eval_expr) (by wram_words)
    ⟨output + 6, rfl, by omega⟩ ?_
  intro next2 memory2 position2 post2
  change next2 = output + 6 + 3 ∧ ListAt memory2 (output + 6) [1, 0, 0] ∧
    (∀ address, address < output + 6 ∨ output + 6 + 3 ≤ address →
      memory2 address = memory1 address) at post2
  obtain ⟨next2_eq, block2, frame2⟩ := post2
  have next2_eq' : next2 = output + 9 := by omega
  clear next2_eq
  subst next2
  have joined2 := append_blocks joined1.1 joined1.2 block2 frame2
  have end3Word : output + 12 < 2 ^ w := by omega
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) storeInstalled 1 0 capacity)
    (vs := [1, 0, capacity, output + 9]) (by eval_expr) (by wram_words)
    ⟨output + 9, rfl, by omega⟩ ?_
  intro next3 memory3 position3 post3
  change next3 = output + 9 + 3 ∧ ListAt memory3 (output + 9) [1, 0, capacity] ∧
    (∀ address, address < output + 9 ∨ output + 9 + 3 ≤ address →
      memory3 address = memory2 address) at post3
  obtain ⟨next3_eq, block3, frame3⟩ := post3
  have next3_eq' : next3 = output + 12 := by omega
  clear next3_eq
  subst next3
  have joined3 := append_blocks joined2.1 joined2.2 block3 frame3
  have end4Word : output + 15 < 2 ^ w := by omega
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) storeInstalled 1 sign cost.natAbs)
    (vs := [1, sign, cost.natAbs, output + 12]) (by eval_expr) (by wram_words)
    ⟨output + 12, rfl, by omega⟩ ?_
  intro next4 memory4 position4 post4
  change next4 = output + 12 + 3 ∧ ListAt memory4 (output + 12) [1, sign, cost.natAbs] ∧
    (∀ address, address < output + 12 ∨ output + 12 + 3 ≤ address →
      memory4 address = memory3 address) at post4
  obtain ⟨next4_eq, block4, frame4⟩ := post4
  have next4_eq' : next4 = output + 15 := by omega
  clear next4_eq
  subst next4
  have joined4 := append_blocks joined3.1 joined3.2 block4 frame4
  refine runs_ret_le (v := output + 15) (by eval_expr) ?_ ?_
  · change output + 15 = output + 15 ∧
      ListAt memory4 output (records (edgeFields tail head capacity cost)) ∧
      ∀ address, address < output ∨ output + 15 ≤ address → memory4 address = mem address
    refine ⟨rfl, ?_, ?_⟩
    · simpa [records, edgeFields, Token.words, sign, capacityNotNegative] using joined4.1
    · exact joined4.2
  · simp only [contract, ExecutableRecordStore.contract, Expr.size_reg, Expr.size_bin,
      Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
    norm_num

end BuyAtBulkTight.Solver.ExecutableEdgeRecords

#print axioms BuyAtBulkTight.Solver.ExecutableEdgeRecords.meetsContract
