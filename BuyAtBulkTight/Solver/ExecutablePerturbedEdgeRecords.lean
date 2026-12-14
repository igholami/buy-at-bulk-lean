import BuyAtBulkTight.Solver.ExecutableEdgeRecords

set_option autoImplicit false

/-!
# Constructing the actual perturbed first-call arc fields

The original five-word arc record is read and converted to canonical
field records. The program then replaces its cost magnitude by `K*c+1`,
computed from the stored original magnitude and the supplied multiplier.
For the first MCF call, `K = U*m+1`. Original costs are nonnegative, as in
the split network built from retained buying and rental coefficients.

This is an actual bounded WordRAM multiplication, addition and write; the
perturbed cost list is a proved output rather than a supplied input.
-/

namespace BuyAtBulkTight.Solver.ExecutablePerturbedEdgeRecords

open WordRAM MinCostFlow.Scaling.Machine ExecutableInputLayout

def perturbedCost (K : ℕ) (cost : ℤ) : ℤ := (K : ℤ) * cost + 1

theorem perturbedCost_nonnegative (K : ℕ) (cost : ℤ) (nonnegative : 0 ≤ cost) :
    0 ≤ perturbedCost K cost := by
  unfold perturbedCost
  positivity

theorem perturbedCost_natAbs (K : ℕ) (cost : ℤ) (nonnegative : 0 ≤ cost) :
    (perturbedCost K cost).natAbs = K * cost.natAbs + 1 := by
  have cast : ((perturbedCost K cost).natAbs : ℤ) = ((K * cost.natAbs + 1 : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg (perturbedCost_nonnegative K cost nonnegative)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.natAbs_of_nonneg nonnegative,
      perturbedCost]
  exact_mod_cast cast

theorem records_set_cost (tail head capacity K : ℕ) (cost : ℤ) (nonnegative : 0 ≤ cost) :
    (records (ExecutableEdgeRecords.edgeFields tail head capacity cost)).set 14
      (K * cost.natAbs + 1) =
        records (ExecutableEdgeRecords.edgeFields tail head capacity (perturbedCost K cost)) := by
  simp [ExecutableEdgeRecords.edgeFields, records, Token.words,
    not_lt.mpr nonnegative, not_lt.mpr (perturbedCost_nonnegative K cost nonnegative),
    perturbedCost_natAbs K cost nonnegative]

/-- Arguments `[originalArc, output, multiplier]`. -/
def body (edgeCall : ℕ) : Stmt :=
  .assign 3 (.load (.bin .add (.reg 0) (.const 4))) ;;
  .call 4 edgeCall [.reg 0, .reg 1] ;;
  .store (.bin .add (.reg 1) (.const 14))
    (.bin .add (.bin .mul (.reg 2) (.reg 3)) (.const 1)) ;;
  .ret (.reg 4)

def module (b : ℕ) : List Stmt := body (b + 1) :: ExecutableEdgeRecords.module (b + 1)

def contract (w tail head capacity K : ℕ) (cost : ℤ) : Contract where
  pre args mem := ∃ input output, args = [input, output, K] ∧
    ListAt mem input (ExecutableEdgeRecords.edgeWords tail head capacity cost) ∧
    input + 5 ≤ output ∧ output + 15 < 2 ^ w ∧
    (∀ value ∈ ExecutableEdgeRecords.edgeWords tail head capacity cost, value < 2 ^ w) ∧
    K * cost.natAbs + 1 < 2 ^ w
  post args mem returned mem' := returned = args.getD 1 0 + 15 ∧
    ListAt mem' (args.getD 1 0)
      (records (ExecutableEdgeRecords.edgeFields tail head capacity (perturbedCost K cost))) ∧
    ∀ address, address < args.getD 1 0 ∨ args.getD 1 0 + 15 ≤ address → mem' address = mem address
  cost _ _ := 500

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (tail head capacity K : ℕ) (cost : ℤ)
    (nonnegative : 0 ≤ cost) :
    MeetsContract w host b (contract w tail head capacity K cost) := by
  have edgeCall := ExecutableEdgeRecords.meetsContract (w := w) (hasAt_tail installed)
    tail head capacity cost
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨input, output, rfl, inputAt, before, space, fieldsWord, perturbedWord⟩ := pre
  have inputWord : input < 2 ^ w := words input (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have multiplierWord : K < 2 ^ w := words K (by simp)
  have fourWord : 4 < 2 ^ w := by omega
  have fourteenWord : 14 < 2 ^ w := by omega
  have oneWord : 1 < 2 ^ w := by omega
  have inputMagnitudeWord : input + 4 < 2 ^ w := by omega
  have outputMagnitudeWord : output + 14 < 2 ^ w := by omega
  have magnitudeWord : cost.natAbs < 2 ^ w := fieldsWord _ (by simp [ExecutableEdgeRecords.edgeWords])
  have productWord : K * cost.natAbs < 2 ^ w := by omega
  have magnitudeAt : mem (input + 4) = cost.natAbs := inputAt 4 (by change 4 < 5; decide)
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := cost.natAbs) (by eval_expr) ?_
  refine runs_seq_call_le edgeCall (vs := [input, output]) (by eval_expr) (by wram_words)
    ⟨input, output, rfl, inputAt, before, space, fieldsWord⟩ ?_
  intro returned edgeMemory edgePos edgePost
  change returned = output + 15 ∧
    ListAt edgeMemory output (records (ExecutableEdgeRecords.edgeFields tail head capacity cost)) ∧
    (∀ address, address < output ∨ output + 15 ≤ address → edgeMemory address = mem address) at edgePost
  obtain ⟨returned_eq, edgeAt, edgeFrame⟩ := edgePost
  have returnedWord : returned < 2 ^ w := by omega
  refine runs_seq_store_le (x := output + 14) (v := K * cost.natAbs + 1)
    (by eval_expr) (by eval_expr) ?_
  let finalMemory := Function.update edgeMemory (output + 14) (K * cost.natAbs + 1)
  have finalAt : ListAt finalMemory output
      (records (ExecutableEdgeRecords.edgeFields tail head capacity (perturbedCost K cost))) := by
    rw [← records_set_cost tail head capacity K cost nonnegative]
    exact edgeAt.set (i := 14) (v := K * cost.natAbs + 1) (by change 14 < 15; decide)
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨returned_eq, finalAt, ?_⟩
    intro address outside
    change address < output ∨ output + 15 ≤ address at outside
    change Function.update edgeMemory (output + 14) (K * cost.natAbs + 1) address = mem address
    rw [Function.update_of_ne (by omega)]
    exact edgeFrame address outside
  · simp only [contract, ExecutableEdgeRecords.contract, Expr.size_reg, Expr.size_bin,
      Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
    omega

end BuyAtBulkTight.Solver.ExecutablePerturbedEdgeRecords

#print axioms BuyAtBulkTight.Solver.ExecutablePerturbedEdgeRecords.meetsContract
