import BuyAtBulkTight.Solver.ExecutableArcStore
import BuyAtBulkTight.Solver.ExecutableActiveRecoveryLayout

set_option autoImplicit false

/-!
# Constructing one active recovery arc from a stored first-flow value

The input arc and the corresponding returned flow cell are both read from
memory. The forward procedure tests flow < upper; the reverse procedure
tests 0 < flow and canonically negates the signed cost. Active capacities
are n+1. Both procedures write the exact five-word recovery graph record.

The reverse-sign calculation uses the proved upstream identity from
`MinCostFlow/Scaling/ResidualLayout.lean`, Apache-2.0, commit
ed429e34c6c83449d922cad76e1cb47f26d7c4bf (Mahdi JafariRaviz).
-/

namespace BuyAtBulkTight.Solver.ExecutableActiveArc

open WordRAM MinCostFlow.Scaling.Machine ExecutableGraphRecords

def activeArc (reverse : Bool) (n : ℕ) (arc : ArcRecord) (flow : ℕ) : ArcRecord where
  tail := if reverse then arc.head else arc.tail
  head := if reverse then arc.tail else arc.head
  capacity := if (if reverse then 0 < flow else flow < arc.capacity) then n + 1 else 0
  cost := if reverse then -arc.cost else arc.cost

/-- Arguments `[arcRecord, flowCell, vertexCount, output]`. The direction
is fixed in the procedure syntax. -/
def body (reverse : Bool) (storeArc : ℕ) : Stmt :=
  .assign 4 (.load (.reg 0)) ;;
  .assign 5 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .assign 6 (.load (.bin .add (.reg 0) (.const 2))) ;;
  .assign 7 (.load (.bin .add (.reg 0) (.const 3))) ;;
  .assign 8 (.load (.bin .add (.reg 0) (.const 4))) ;;
  .assign 9 (.load (.reg 1)) ;;
  .call 10 storeArc
    [if reverse then .reg 5 else .reg 4,
      if reverse then .reg 4 else .reg 5,
      .bin .mul (if reverse then .bin .lt (.const 0) (.reg 9)
        else .bin .lt (.reg 9) (.reg 6)) (.bin .add (.reg 2) (.const 1)),
      if reverse then .bin .mul (.bin .sub (.const 1) (.reg 7))
        (.bin .lt (.const 0) (.reg 8)) else .reg 7,
      .reg 8, .reg 3] ;;
  .ret (.reg 10)

def module (reverse : Bool) (b : ℕ) : List Stmt :=
  body reverse (b + 1) :: ExecutableArcStore.module

def contract (w : ℕ) (reverse : Bool) (n : ℕ) (arc : ArcRecord) (flow : ℕ) : Contract where
  pre args mem := ∃ input flowCell output, args = [input, flowCell, n, output] ∧
    ListAt mem input arc.words ∧ mem flowCell = flow ∧
    input + 5 ≤ output ∧ flowCell < output ∧ output + 5 < 2 ^ w ∧
    n + 1 < 2 ^ w ∧ flow < 2 ^ w ∧ ∀ value ∈ arc.words, value < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 3 0 + 5 ∧
    ListAt mem' (args.getD 3 0) (activeArc reverse n arc flow).words ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + 5 ≤ address →
      mem' address = mem address
  cost _ _ := 200

theorem module_noRand (reverse : Bool) (b : ℕ) :
    ∀ statement ∈ module reverse b, statement.NoRand := by
  intro statement member
  rcases List.mem_cons.mp member with rfl | member
  · cases reverse <;> simp only [body, Stmt.NoRand, Bool.false_eq_true,
      ↓reduceIte, and_self]
  · exact ExecutableArcStore.module_noRand statement member

theorem meetsContract {w b : ℕ} {host : Program} (reverse : Bool)
    (installed : host.HasAt b (module reverse b)) (n : ℕ) (arc : ArcRecord) (flow : ℕ) :
    MeetsContract w host b (contract w reverse n arc flow) := by
  have storeInstalled : host.HasAt (b + 1) ExecutableArcStore.module := hasAt_tail installed
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨input, flowCell, output, rfl, inputAt, flowAt, before, flowBefore,
    space, nWord, flowWord, fieldsWord⟩ := pre
  have inputWord : input < 2 ^ w := words input (by simp)
  have flowCellWord : flowCell < 2 ^ w := words flowCell (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have zeroWord : 0 < 2 ^ w := by omega
  have oneWord : 1 < 2 ^ w := by omega
  have twoWord : 2 < 2 ^ w := by omega
  have threeWord : 3 < 2 ^ w := by omega
  have fourWord : 4 < 2 ^ w := by omega
  have countWord : n < 2 ^ w := by omega
  have address1 : input + 1 < 2 ^ w := by omega
  have address2 : input + 2 < 2 ^ w := by omega
  have address3 : input + 3 < 2 ^ w := by omega
  have address4 : input + 4 < 2 ^ w := by omega
  have tailWord : arc.tail < 2 ^ w := fieldsWord arc.tail (by simp [ArcRecord.words, ExecutableEdgeRecords.edgeWords])
  have headWord : arc.head < 2 ^ w := fieldsWord arc.head (by simp [ArcRecord.words, ExecutableEdgeRecords.edgeWords])
  have capacityWord : arc.capacity < 2 ^ w := fieldsWord arc.capacity (by simp [ArcRecord.words, ExecutableEdgeRecords.edgeWords])
  let sign : ℕ := if arc.cost < 0 then 1 else 0
  have signWord : sign < 2 ^ w := by dsimp [sign]; split <;> omega
  have magnitudeWord : arc.cost.natAbs < 2 ^ w := fieldsWord arc.cost.natAbs (by simp [ArcRecord.words, ExecutableEdgeRecords.edgeWords])
  have forwardTestWord : (if flow < arc.capacity then 1 else 0 : ℕ) < 2 ^ w := by split <;> omega
  have reverseTestWord : (if 0 < flow then 1 else 0 : ℕ) < 2 ^ w := by split <;> omega
  have forwardCapacityWord : (if flow < arc.capacity then n + 1 else 0) < 2 ^ w := by split <;> omega
  have reverseCapacityWord : (if 0 < flow then n + 1 else 0) < 2 ^ w := by split <;> omega
  have signFlipWord : 1 - sign < 2 ^ w := by omega
  have nonzeroWord : (if 0 < arc.cost.natAbs then 1 else 0 : ℕ) < 2 ^ w := by split <;> omega
  have reverseSignWord : (if -arc.cost < 0 then 1 else 0 : ℕ) < 2 ^ w := by split <;> omega
  have reverseProductWord : (1 - sign) * (if 0 < arc.cost.natAbs then 1 else 0) < 2 ^ w := by
    rw [show sign = (if arc.cost < 0 then 1 else 0) from rfl, ← negatedCostSign_eq]
    exact reverseSignWord
  obtain ⟨tailAt, rest⟩ := listAt_cons.mp inputAt
  obtain ⟨headAt, rest⟩ := listAt_cons.mp rest
  obtain ⟨capacityAt, rest⟩ := listAt_cons.mp rest
  obtain ⟨signAt, rest⟩ := listAt_cons.mp rest
  obtain ⟨magnitudeAt, _⟩ := listAt_cons.mp rest
  change mem (input + 1) = arc.head at headAt
  have capacityAt' : mem (input + 2) = arc.capacity := by simpa only [Nat.add_assoc] using capacityAt
  have signAt' : mem (input + 3) = sign := by simpa only [Nat.add_assoc] using signAt
  have magnitudeAt' : mem (input + 4) = arc.cost.natAbs := by simpa only [Nat.add_assoc] using magnitudeAt
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := arc.tail) (by eval_expr) ?_
  refine runs_seq_assign_le (v := arc.head) (by eval_expr) ?_
  refine runs_seq_assign_le (v := arc.capacity) (by eval_expr) ?_
  refine runs_seq_assign_le (v := sign) (by eval_expr) ?_
  refine runs_seq_assign_le (v := arc.cost.natAbs) (by eval_expr) ?_
  refine runs_seq_assign_le (v := flow) (by eval_expr) ?_
  cases reverse with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have productWord : (if flow < arc.capacity then 1 else 0) * (n + 1) < 2 ^ w := by
        split <;> simp_all
      refine runs_seq_call_le (ExecutableArcStore.meetsContract (w := w) storeInstalled
        arc.tail arc.head (if flow < arc.capacity then n + 1 else 0) sign arc.cost.natAbs)
        (vs := [arc.tail, arc.head, if flow < arc.capacity then n + 1 else 0, sign, arc.cost.natAbs, output]) ?_
        (by wram_words) ⟨output, rfl, space⟩ ?_
      · have product_eq : (if flow < arc.capacity then 1 else 0) * (n + 1) =
            (if flow < arc.capacity then n + 1 else 0) := by split <;> simp_all
        rw [← product_eq]
        eval_expr
      · intro returned finalMemory finalPos post
        change returned = output + 5 ∧
          ListAt finalMemory output [arc.tail, arc.head, if flow < arc.capacity then n + 1 else 0, sign, arc.cost.natAbs] ∧
          (∀ address, address < output ∨ output + 5 ≤ address → finalMemory address = mem address) at post
        have returnedWord : returned < 2 ^ w := by omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · simpa only [contract, Outcome.value, activeArc, ArcRecord.words, ExecutableEdgeRecords.edgeWords,
            List.getD_cons_succ, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, sign] using post
        · simp only [contract, ExecutableArcStore.contract, Expr.size_reg, Expr.size_bin,
            Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
          norm_num
  | true =>
      simp only [↓reduceIte]
      have productWord : (if 0 < flow then 1 else 0) * (n + 1) < 2 ^ w := by
        split <;> simp_all
      refine runs_seq_call_le (ExecutableArcStore.meetsContract (w := w) storeInstalled
        arc.head arc.tail (if 0 < flow then n + 1 else 0) (if -arc.cost < 0 then 1 else 0) arc.cost.natAbs)
        (vs := [arc.head, arc.tail, if 0 < flow then n + 1 else 0,
          if -arc.cost < 0 then 1 else 0, arc.cost.natAbs, output]) ?_
        (by wram_words) ⟨output, rfl, space⟩ ?_
      · have product_eq : (if 0 < flow then 1 else 0) * (n + 1) =
            (if 0 < flow then n + 1 else 0) := by split <;> simp_all
        rw [← product_eq, negatedCostSign_eq]
        change _ = some [arc.head, arc.tail, _, (1 - sign) * _, arc.cost.natAbs, output]
        eval_expr
      · intro returned finalMemory finalPos post
        change returned = output + 5 ∧
          ListAt finalMemory output [arc.head, arc.tail, if 0 < flow then n + 1 else 0,
            if -arc.cost < 0 then 1 else 0, arc.cost.natAbs] ∧
          (∀ address, address < output ∨ output + 5 ≤ address → finalMemory address = mem address) at post
        have returnedWord : returned < 2 ^ w := by omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · simpa only [contract, Outcome.value, activeArc, ArcRecord.words, ExecutableEdgeRecords.edgeWords,
            List.getD_cons_succ, List.getD_cons_zero, ↓reduceIte, Int.natAbs_neg] using post
        · simp only [contract, ExecutableArcStore.contract, Expr.size_reg, Expr.size_bin,
            Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
          norm_num

end BuyAtBulkTight.Solver.ExecutableActiveArc

#print axioms BuyAtBulkTight.Solver.ExecutableActiveArc.meetsContract
