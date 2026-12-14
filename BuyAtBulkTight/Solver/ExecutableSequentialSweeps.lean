import BuyAtBulkTight.Solver.ExecutableSequentialSweepsModel

set_option autoImplicit false

/-! The actual outer sweep driver. Each completed sweep saves its raw
flow pointers; all but the last execute the proved rounded discount.
The working and saved pointer tables are separate explicit memory ranges. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialSweeps

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse
open ExecutableSequential ExecutableSequentialLoop ExecutableOrderedResourceArcs

/-- Arguments `[coefficients,n,records,h,M,K,flowTable,savedTable,T,heap]`. -/
def body (self sweepCall discountCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 8) (.const 0)) (.ret (.reg 9))
    (.call 10 sweepCall [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7, .reg 9] ;;
     .cond (.bin .eq (.reg 8) (.const 1)) (.ret (.reg 10))
       (.call 11 discountCall [.bin .sub (.bin .sub (.reg 10) (.reg 3))
          (.bin .mul (.const 3) (.reg 1)), .reg 1, .reg 5, .reg 10] ;;
        .call 12 self [.bin .sub (.reg 11) (.bin .mul (.const 3) (.reg 1)), .reg 1,
          .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .bin .add (.reg 7) (.const 1),
          .bin .sub (.reg 8) (.const 1), .reg 11] ;;
        .ret (.reg 12)))

def discountBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  b + 1 + (ExecutableSavedSweep.module solver (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body b (b + 1) (discountBase solver b) ::
    (ExecutableSavedSweep.module solver (b + 1) ++ ExecutableDiscountArray.module (discountBase solver b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

def coefficientBase (coefficient returned n h T : ℕ) : ℕ :=
  if T = 0 then coefficient else returned - h - 3 * n

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (darts rentals : Fin h → ℕ)
local instance sweepsDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance sweepsDecidableRel (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _
local instance sweepsPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def contract (B K w guard limit flowTable T : ℕ) (x : GridOpening (Fin n) c) (row : Fin n → ℤ) : Contract where
  pre args mem := ∃ coefficient table savedTable heap,
    args = [coefficient, n, table, h, c.denominator, K, flowTable, savedTable, T, heap] ∧
    (ExecutableSequentialLoop.contract family c solver coins B K w guard limit
      (ExecutableSavedSweep.entries darts rentals flowTable) x row).pre
      [coefficient, n, table, h, c.denominator, K, heap] mem ∧
    flowTable + h ≤ guard ∧ savedTable + T ≤ guard ∧
    (savedTable + T ≤ flowTable ∨ flowTable + h ≤ savedTable) ∧
    heap + allocation family c solver B (ExecutableSavedSweep.entries darts rentals flowTable) * T ≤ limit ∧
    discountScalar c.denominator K B < 2 ^ w
  post args before returned after :=
    args.getD 9 0 ≤ returned ∧
    returned ≤ args.getD 9 0 + allocation family c solver B (ExecutableSavedSweep.entries darts rentals flowTable) * T ∧
    returned < 2 ^ w ∧
    guard ≤ coefficientBase (args.getD 0 0) returned n h T ∧
    coefficientBase (args.getD 0 0) returned n h T + 3 * n ≤ returned ∧
    ListAt after (coefficientBase (args.getD 0 0) returned n h T)
      (inputWords (family.records c (finalOpening family c solver coins x T)
        (rowAfter family (ExecutableSavedSweep.entries darts rentals flowTable) row T))) ∧
    SavedRange family c solver coins x (args.getD 9 0) returned (args.getD 7 0) after T ∧
    ZeroFrom after returned ∧
    ∀ address < args.getD 9 0,
      (∀ i : Fin h, address ≠ flowTable + i.val) →
      (address < args.getD 7 0 ∨ args.getD 7 0 + T ≤ address) → after address = before address
  cost _ _ := instructionUnit family c solver B (ExecutableSavedSweep.entries darts rentals flowTable) * T + 40

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module solver b))
    (B K guard limit flowTable : ℕ) (requests : 0 < h)
    (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (T : ℕ) (x : GridOpening (Fin n) c) (row : Fin n → ℤ) (rowBound : ∀ v, (row v).natAbs ≤ B) :
    MeetsContract w host b (contract family c solver coins darts rentals B K w guard limit flowTable T x row) := by
  let records := ExecutableSavedSweep.entries darts rentals flowTable
  let D := allocation family c solver B records
  induction T generalizing x row with
  | zero =>
      apply meetsContract_of_runs installed.head
      intro args mem pos hostCoins words pre
      obtain ⟨coefficient, table, savedTable, heap, rfl, loopPre, _, _, _, _, _⟩ := pre
      obtain ⟨coef, tab, oldHeap, argumentEq, coefficientLower, coefficientBefore, coefficientAt,
        _, _, _, fresh, _, _, _, _, _, _⟩ := loopPre
      have coefficientEq : coefficient = coef := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) argumentEq
      have heapEq : heap = oldHeap := by simpa using congrArg (fun xs : List ℕ => xs.getD 6 0) argumentEq
      subst coef
      subst oldHeap
      have heapWord : heap < 2 ^ w := words heap (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := heap) (by eval_expr) ?_ ?_
        · exact ⟨le_rfl, by change heap ≤ heap; exact le_rfl, heapWord, coefficientLower,
            coefficientBefore, coefficientAt, trivial, fresh, fun _ _ _ _ => rfl⟩
        · simp [contract, Expr.size_reg, Expr.size_const, Expr.size_bin]
  | succ T induction =>
      have sweepCall := ExecutableSavedSweep.meetsContract family c solver coins darts rentals (w := w)
        (hasAt_append_left (hasAt_tail installed)) B K guard limit flowTable requests positive eta buying rental x row
      have rowNextBound := finalRow_bound family B row records rowBound rental
      have discountCall := ExecutableSequentialDiscount.meetsContract family c (w := w)
        (hasAt_append_right (hasAt_tail installed)) B K positive eta
        (finish family c solver coins x) (finalRow family row records) buying rowNextBound
      apply meetsContract_of_runs installed.head
      intro args mem pos hostCoins words pre
      obtain ⟨coefficient, table, savedTable, heap, rfl, loopPre, flowBefore, savedBefore,
        disjoint, totalSpace, scalar⟩ := pre
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have nWord : n < 2 ^ w := words n (by simp)
      have tableWord : table < 2 ^ w := words table (by simp)
      have hWord : h < 2 ^ w := words h (by simp)
      have MWord : c.denominator < 2 ^ w := words _ (by simp)
      have KWord : K < 2 ^ w := words K (by simp)
      have flowWord : flowTable < 2 ^ w := words flowTable (by simp)
      have savedWord : savedTable < 2 ^ w := words savedTable (by simp)
      have countWord : T + 1 < 2 ^ w := words _ (by simp)
      have heapWord : heap < 2 ^ w := words heap (by simp)
      have facts := loopPre
      obtain ⟨coef, tab, oldHeap, argumentEq, coefficientLower, coefficientBefore, coefficientAt,
        tableLower, tableBefore, tableAt, fresh, oldSpace, limitWord, smallWords, data, budgets, different⟩ := facts
      have coefficientEq : coefficient = coef := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) argumentEq
      have tableEq : table = tab := by simpa using congrArg (fun xs : List ℕ => xs.getD 2 0) argumentEq
      have heapEq : heap = oldHeap := by simpa using congrArg (fun xs : List ℕ => xs.getD 6 0) argumentEq
      subst coef
      subst tab
      subst oldHeap
      have guardBefore : guard ≤ heap := by omega
      have oneWord : 1 < 2 ^ w := by omega
      have tripleWord : 3 * n < 2 ^ w := by omega
      have delta : allocations family c solver B records + h + 3 * n = D := rfl
      change heap + D * (T + 1) ≤ limit at totalSpace
      rw [Nat.mul_succ] at totalSpace
      have sweepSpace : heap + allocations family c solver B records + h ≤ limit := by omega
      have saveCellDifferent : ∀ i : Fin h, savedTable ≠ flowTable + i.val := by
        intro i
        have within := i.isLt
        omega
      have sweepPre : (ExecutableSavedSweep.contract family c solver coins darts rentals B K w guard limit flowTable x row).pre
          [coefficient, n, table, h, c.denominator, K, flowTable, savedTable, heap] mem :=
        ⟨coefficient, table, savedTable, heap, rfl, loopPre, flowBefore, by omega, sweepSpace⟩
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_seq_call_le sweepCall
          (vs := [coefficient, n, table, h, c.denominator, K, flowTable, savedTable, heap])
          (by eval_expr) (by wram_words) sweepPre ?_
        intro savedEnd savedMemory savedPos savedPost
        obtain ⟨sweepEnd, savedEq, savedWord, sweepLower, sweepUpper, baseLower, coefficientsAt,
          savedPointer, snapshot, savedFresh, savedFrame⟩ := savedPost
        change savedEnd = sweepEnd + h at savedEq
        change heap ≤ sweepEnd at sweepLower
        change sweepEnd ≤ heap + allocations family c solver B records at sweepUpper
        change savedMemory savedTable = sweepEnd at savedPointer
        change Snapshot family c solver coins x heap sweepEnd sweepEnd savedMemory at snapshot
        change ∀ address < heap, address ≠ savedTable →
          (∀ i : Fin h, address ≠ flowTable + i.val) → savedMemory address = mem address at savedFrame
        change ListAt savedMemory (sweepEnd - 3 * n)
          (inputWords (family.records c (finalState family c solver coins x records)
            (finalRow family row records))) at coefficientsAt
        have finishEq : finalState family c solver coins x records = finish family c solver coins x :=
          finalState_schedule family c solver coins darts rentals (fun i => flowTable + i.val) x
        rw [finishEq] at coefficientsAt
        have savedGrowth : heap ≤ savedEnd := by omega
        have savedBound : savedEnd + 3 * n ≤ heap + D := by omega
        have headSaved : SavedAt family c solver coins x heap savedEnd savedTable savedMemory := by
          refine ⟨by rw [savedPointer]; exact sweepLower, by rw [savedPointer, savedEq], ?_⟩
          rw [savedPointer]
          intro i
          exact ⟨(snapshot i).1, (snapshot i).2.1.trans (by omega), (snapshot i).2.2⟩
        have outputBase : savedEnd - h - 3 * n = sweepEnd - 3 * n := by rw [savedEq, Nat.add_sub_cancel]
        wram_step
        · have last : T = 0 := by omega
          subst T
          refine runs_ret_le (v := savedEnd) (by eval_expr) ?_ ?_
          · change heap ≤ savedEnd ∧ savedEnd ≤ heap + D * 1 ∧ savedEnd < 2 ^ w ∧
              guard ≤ savedEnd - h - 3 * n ∧ savedEnd - h - 3 * n + 3 * n ≤ savedEnd ∧
              ListAt savedMemory (savedEnd - h - 3 * n)
                (inputWords (family.records c (finish family c solver coins x) (finalRow family row records))) ∧
              SavedRange family c solver coins x heap savedEnd savedTable savedMemory 1 ∧
              ZeroFrom savedMemory savedEnd ∧
              ∀ address < heap, (∀ i : Fin h, address ≠ flowTable + i.val) →
                (address < savedTable ∨ savedTable + 1 ≤ address) → savedMemory address = mem address
            refine ⟨savedGrowth, by omega, savedWord, by rwa [outputBase], by omega,
              by rwa [outputBase], ⟨headSaved, trivial⟩, savedFresh, ?_⟩
            intro address before exceptFlow exceptSaved
            exact savedFrame address before (by omega) exceptFlow
          · simp only [contract, instructionUnit, ExecutableSavedSweep.contract, Nat.mul_one,
              Expr.size_reg, Expr.size_const, Expr.size_bin, argsSize_cons, argsSize_nil, records]
            omega
        · have remaining : 0 < T := by omega
          have discountedSpace : savedEnd + 3 * n < 2 ^ w := by omega
          have baseWord : savedEnd - h - 3 * n < 2 ^ w :=
            (Nat.sub_le _ _).trans_lt ((Nat.sub_le _ _).trans_lt savedWord)
          have firstSubWord : savedEnd - h < 2 ^ w := (Nat.sub_le _ _).trans_lt savedWord
          have discountPre : (ExecutableSequentialDiscount.contract family c B K w
              (finish family c solver coins x) (finalRow family row records)).pre
              [savedEnd - h - 3 * n, n, K, savedEnd] savedMemory :=
            ⟨savedEnd - h - 3 * n, savedEnd, rfl, by rwa [outputBase], by omega,
              savedFresh, discountedSpace, scalar⟩
          refine runs_seq_call_le discountCall (vs := [savedEnd - h - 3 * n, n, K, savedEnd])
            (by eval_expr) (by wram_words) discountPre ?_
          intro discounted discountMemory discountPos discountPost
          change discounted = savedEnd + 3 * n ∧ discounted < 2 ^ w ∧
            ListAt discountMemory savedEnd (inputWords (family.records c (next family c solver coins x)
              (finalRow family row records))) ∧ ZeroFrom discountMemory discounted ∧
            (∀ address < savedEnd, discountMemory address = savedMemory address) at discountPost
          obtain ⟨discountedEq, discountedWord, discountedAt, discountedFresh, discountFrame⟩ := discountPost
          have discountGrowth : heap ≤ discounted := by omega
          have discountBound : discounted ≤ heap + D := by omega
          have nextCoefficientWord : discounted - 3 * n < 2 ^ w := (Nat.sub_le _ _).trans_lt discountedWord
          have nextSavedWord : savedTable + 1 < 2 ^ w := by omega
          have remainingWord : T < 2 ^ w := by omega
          have immutableFrame : ∀ address, guard ≤ address → address < heap → discountMemory address = mem address := by
            intro address above below
            refine (discountFrame address (by omega)).trans (savedFrame address below (by omega) ?_)
            intro i
            have within := i.isLt
            omega
          have tableRetained : ListAt discountMemory table (tableWords family records) := by
            intro k within
            rw [immutableFrame _ (by omega) (by
              rw [tableWords_length] at within
              change table + 6 * records.length ≤ heap at tableBefore
              omega)]
            exact tableAt k within
          have dataRetained : ∀ entry ∈ records, entry.DataAt family guard discounted discountMemory := by
            intro entry member
            exact (data entry member).preserve family discountGrowth immutableFrame
          have remainingSpace : discounted + D * T ≤ limit := by omega
          have loopSpace : discounted + allocations family c solver B records ≤ limit := by
            have oneDelta : D ≤ D * T := Nat.le_mul_of_pos_right _ remaining
            omega
          have tailLoopPre : (ExecutableSequentialLoop.contract family c solver coins B K w guard limit records
              (next family c solver coins x) (finalRow family row records)).pre
              [discounted - 3 * n, n, table, h, c.denominator, K, discounted] discountMemory := by
            refine ⟨discounted - 3 * n, table, discounted, ?_, by omega, by omega, ?_,
              tableLower, tableBefore.trans discountGrowth, tableRetained, discountedFresh, loopSpace, limitWord, smallWords,
              dataRetained, budgets, different⟩
            · have count : records.length = h := List.length_ofFn
              rw [count]
            · simpa only [discountedEq, Nat.add_sub_cancel] using discountedAt
          have tailPre : (contract family c solver coins darts rentals B K w guard limit flowTable T
              (next family c solver coins x) (finalRow family row records)).pre
              [discounted - 3 * n, n, table, h, c.denominator, K, flowTable, savedTable + 1, T, discounted] discountMemory :=
            ⟨discounted - 3 * n, table, savedTable + 1, discounted, rfl, tailLoopPre, flowBefore,
              by omega, by omega, remainingSpace, scalar⟩
          refine runs_seq_call_le (induction (next family c solver coins x) (finalRow family row records) rowNextBound)
            (vs := [discounted - 3 * n, n, table, h, c.denominator, K, flowTable, savedTable + 1, T, discounted])
            (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, oneWord, remainingWord])
            (by wram_words) tailPre ?_
          intro returned finalMemory finalPos tailPost
          change discounted ≤ returned ∧ returned ≤ discounted + D * T ∧ returned < 2 ^ w ∧
            guard ≤ coefficientBase (discounted - 3 * n) returned n h T ∧
            coefficientBase (discounted - 3 * n) returned n h T + 3 * n ≤ returned ∧
            ListAt finalMemory (coefficientBase (discounted - 3 * n) returned n h T)
              (inputWords (family.records c (finalOpening family c solver coins (next family c solver coins x) T)
                (rowAfter family records (finalRow family row records) T))) ∧
            SavedRange family c solver coins (next family c solver coins x) discounted returned (savedTable + 1) finalMemory T ∧
            ZeroFrom finalMemory returned ∧
            (∀ address < discounted, (∀ i : Fin h, address ≠ flowTable + i.val) →
              (address < savedTable + 1 ∨ savedTable + 1 + T ≤ address) → finalMemory address = discountMemory address) at tailPost
          simp only [coefficientBase, if_neg (by omega : T ≠ 0)] at tailPost
          obtain ⟨returnedLower, returnedUpper, returnedWord, returnedBaseLower, returnedBaseUpper,
            finalAt, finalSaved, finalFresh, tailFrame⟩ := tailPost
          have headDiscounted : SavedAt family c solver coins x heap savedEnd savedTable discountMemory :=
            headSaved.preserve family c solver coins (discountFrame savedTable (by omega))
              (fun address _ below => discountFrame address below)
          have headRetained : SavedAt family c solver coins x heap savedEnd savedTable finalMemory := by
            apply headDiscounted.preserve family c solver coins
            · exact tailFrame savedTable (by omega) saveCellDifferent (Or.inl (by omega))
            · intro address above below
              refine tailFrame address (by omega) ?_ (Or.inr (by omega))
              intro i
              have within := i.isLt
              omega
          refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
          · change heap ≤ returned ∧ returned ≤ heap + D * (T + 1) ∧ returned < 2 ^ w ∧
              guard ≤ returned - h - 3 * n ∧ returned - h - 3 * n + 3 * n ≤ returned ∧
              ListAt finalMemory (returned - h - 3 * n)
                (inputWords (family.records c (finalOpening family c solver coins x (T + 1))
                  (rowAfter family records row (T + 1)))) ∧
              SavedRange family c solver coins x heap returned savedTable finalMemory (T + 1) ∧
              ZeroFrom finalMemory returned ∧
              ∀ address < heap, (∀ i : Fin h, address ≠ flowTable + i.val) →
                (address < savedTable ∨ savedTable + (T + 1) ≤ address) → finalMemory address = mem address
            refine ⟨discountGrowth.trans returnedLower, ?_, returnedWord, returnedBaseLower, returnedBaseUpper,
              ?_, ?_, finalFresh, ?_⟩
            · rw [Nat.mul_succ]
              omega
            · simpa only [finalOpening, if_neg (by omega : T ≠ 0), rowAfter] using finalAt
            · exact ⟨headRetained.weaken family c solver coins le_rfl (by omega),
                finalSaved.weaken family c solver coins discountGrowth le_rfl⟩
            · intro address before exceptFlow exceptSaved
              exact (tailFrame address (by omega) exceptFlow (by omega)).trans
                ((discountFrame address (by omega)).trans (savedFrame address before (by omega) exceptFlow))
          · simp only [contract, instructionUnit, ExecutableSavedSweep.contract,
              ExecutableSequentialDiscount.contract, Nat.mul_succ, Expr.size_reg, Expr.size_bin,
              Expr.size_const, argsSize_cons, argsSize_nil, records]
            omega

end BuyAtBulkTight.Solver.ExecutableSequentialSweeps

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSweeps.meetsContract
