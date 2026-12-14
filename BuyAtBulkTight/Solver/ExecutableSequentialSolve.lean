import BuyAtBulkTight.Solver.ExecutableSelectionLayout

set_option autoImplicit false

/-! The actual sequential program runs all sweeps, reads their retained
flow tables, computes their costs, and returns the selected table index.
The approximation postcondition refers to that same physical execution. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialSelection

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential
open ExecutableSequentialLoop ExecutableSequentialSweeps ExecutableCandidateCost

local instance selectionSolveDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance selectionSolveDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

/-- Arguments are the complete sweep driver's ten physical input words.
The return is an index into the saved table at argument seven. -/
def body (sweepsCall minimumCall : ℕ) : Stmt :=
  .call 10 sweepsCall [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5,
    .reg 6, .reg 7, .reg 8, .reg 9] ;;
  .call 11 minimumCall [.reg 7, .reg 8, .reg 2, .reg 3, .reg 1,
    .bin .sub (.bin .sub (.reg 10) (.reg 3)) (.bin .mul (.const 3) (.reg 1))] ;;
  .ret (.reg 11)

def minimumBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  b + 1 + (ExecutableSequentialSweeps.module solver (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (minimumBase solver b) ::
    (ExecutableSequentialSweeps.module solver (b + 1) ++ ExecutableMinimumEntry.module (minimumBase solver b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (darts rentals : Fin h → ℕ)
local instance selectionSolvePaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def instructionBound (B flowTable T : ℕ) : ℕ :=
  instructionUnit family c solver B (ExecutableSavedSweep.entries darts rentals flowTable) * T +
    ExecutableMinimum.work h n * T + 500

def contract (B K w guard limit flowTable T : ℕ) (row : Fin n → ℤ) : Contract where
  pre args mem :=
    (ExecutableSequentialSweeps.contract family c solver coins darts rentals
      B K w guard limit flowTable T (GridOpening.initial c) row).pre args mem ∧
    scalarBound n h c.denominator B < 2 ^ w
  post args before returned after := ∃ heapEnd,
    (ExecutableSequentialSweeps.contract family c solver coins darts rentals
      B K w guard limit flowTable T (GridOpening.initial c) row).post args before heapEnd after ∧
    returned = (ExecutableMinimum.selected
      (ExecutableSavedCosts.candidates family rentals (args.getD 7 0) T after)).1 ∧ returned < T
  cost _ _ := instructionBound family c solver darts rentals B flowTable T

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module solver b))
    (B K guard limit flowTable T : ℕ) (requests : 0 < h) (countPositive : 0 < T)
    (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (row : Fin n → ℤ) (rowBound : ∀ v, (row v).natAbs ≤ B) :
    MeetsContract w host b (contract family c solver coins darts rentals B K w guard limit flowTable T row) := by
  have sweepCall := ExecutableSequentialSweeps.meetsContract family c solver coins darts rentals (w := w)
    (hasAt_append_left (hasAt_tail installed)) B K guard limit flowTable requests positive eta buying rental
    T (GridOpening.initial c) row rowBound
  have minimumInstalled : host.HasAt (minimumBase solver b) (ExecutableMinimumEntry.module (minimumBase solver b)) :=
    hasAt_append_right (hasAt_tail installed)
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨sweepPre, scalar⟩ := pre
  have shape := sweepPre
  obtain ⟨coefficient, records, savedTable, heap, arguments, _⟩ := shape
  subst args
  have nWord : n < 2 ^ w := words n (by simp)
  have hWord : h < 2 ^ w := words h (by simp)
  have recordsWord : records < 2 ^ w := words records (by simp)
  have savedWord : savedTable < 2 ^ w := words savedTable (by simp)
  have countWord : T < 2 ^ w := words T (by simp)
  have threeWord : 3 < 2 ^ w := by dsimp only [scalarBound] at scalar; omega
  apply runs_start_le
  unfold body
  refine runs_seq_call_le sweepCall
    (vs := [coefficient, n, records, h, c.denominator, K, flowTable, savedTable, T, heap])
    (by eval_expr) words sweepPre ?_
  intro heapEnd sweepMemory sweepPos sweepPost
  have minimumPre := selector_pre family c solver coins darts rentals sweepPre sweepPost buying rental scalar
  have endWord : heapEnd < 2 ^ w := sweepPost.2.2.1
  have coefficientEnd := sweepPost.2.2.2.2.1
  have noZero : T ≠ 0 := Nat.ne_of_gt countPositive
  have coefficientEq : ExecutableSequentialSweeps.coefficientBase coefficient heapEnd n h T =
      heapEnd - h - 3 * n := by simp only [ExecutableSequentialSweeps.coefficientBase, if_neg noZero]
  change ExecutableSequentialSweeps.coefficientBase coefficient heapEnd n h T + 3 * n ≤ heapEnd at coefficientEnd
  rw [coefficientEq] at coefficientEnd minimumPre
  have coefficientWord : heapEnd - h - 3 * n < 2 ^ w := by omega
  have minusWord : heapEnd - h < 2 ^ w := (Nat.sub_le _ _).trans_lt endWord
  have tripleWord : 3 * n < 2 ^ w := by omega
  let cs := ExecutableSavedCosts.candidates family rentals savedTable T sweepMemory
  have minimumCall := ExecutableMinimumEntry.meetsContract (w := w) minimumInstalled h n cs
  refine runs_seq_call_le minimumCall
    (vs := [savedTable, T, records, h, n, heapEnd - h - 3 * n])
    (by eval_expr) (by wram_words) minimumPre ?_
  intro index finalMemory finalPos minimumPost
  obtain ⟨indexEq, indexWord, memoryEq⟩ := minimumPost
  subst finalMemory
  have nonempty : cs ≠ [] := by
    intro empty
    have length : cs.length = T := ExecutableSavedCosts.candidates_length family rentals savedTable T sweepMemory
    rw [empty, List.length_nil] at length
    omega
  have indexBound : index < T := by
    rw [indexEq]
    simpa only [cs, ExecutableSavedCosts.candidates_length] using ExecutableMinimum.selected_lt nonempty
  refine runs_ret_le (v := index) (by eval_expr) ?_ ?_
  · exact ⟨heapEnd, sweepPost, indexEq, indexBound⟩
  · simp only [contract, instructionBound, ExecutableSequentialSweeps.contract,
      ExecutableMinimumEntry.contract, cs, ExecutableSavedCosts.candidates_length,
      Expr.size_reg, Expr.size_const, Expr.size_bin, argsSize_cons, argsSize_nil]
    omega

/-- The saved pointer and all raw arcs underlying the returned index
represent that exact sweep of the designated ordered oracle. -/
theorem returned_snapshot {B K w guard limit flowTable T : ℕ} {row : Fin n → ℤ}
    {args : List ℕ} {before after : ℕ → ℕ} {index : ℕ}
    (post : (contract family c solver coins darts rentals B K w guard limit flowTable T row).post
      args before index after) :
    ∃ heapEnd, SavedAt family c solver coins
      (family.system.start c (family.oracle c.denominator c.positive solver coins) index)
      (args.getD 9 0) heapEnd (args.getD 7 0 + index) after := by
  obtain ⟨heapEnd, sweepPost, _, within⟩ := post
  refine ⟨heapEnd, ?_⟩
  have saved := sweepPost.2.2.2.2.2.2.1
  simpa only [Nat.zero_add] using ExecutableSavedCosts.saved_at_start family c solver coins
    (t := 0) saved index within

theorem approximation_meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module solver b))
    (B K guard limit flowTable T : ℕ) (requests : 0 < h) (countPositive : 0 < T)
    (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (row : Fin n → ℤ) (rowBound : ∀ v, (row v).natAbs ≤ B)
    (horizon : Real.log (2 * (c.denominator : ℝ)) ≤ (T : ℝ) * c.eta ^ 2)
    (reference : family.system.FractionalRouting)
    (grid : family.system.gridError c ≤ 2 * c.eta ^ 2 * reference.cost) :
    MeetsContract w host b
      { pre := (contract family c solver coins darts rentals B K w guard limit flowTable T row).pre
        post := fun args before index after =>
          (contract family c solver coins darts rentals B K w guard limit flowTable T row).post args before index after ∧
          (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests index).cost ≤
            (1 + 6 * c.eta) * reference.cost
        cost := (contract family c solver coins darts rentals B K w guard limit flowTable T row).cost } := by
  have execution := meetsContract family c solver coins darts rentals (w := w) installed
    B K guard limit flowTable T requests countPositive positive eta buying rental row rowBound
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := execution args mem pos hostCoins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ⟨post, ?_⟩, bound⟩
  obtain ⟨heapEnd, sweepPost, indexEq, _⟩ := post
  rw [indexEq]
  exact ExecutableSavedCosts.selected_approximation family c solver coins rentals requests countPositive
    sweepPost.2.2.2.2.2.2.1 horizon reference grid

end BuyAtBulkTight.Solver.ExecutableSequentialSelection

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.meetsContract
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.returned_snapshot
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.approximation_meetsContract
