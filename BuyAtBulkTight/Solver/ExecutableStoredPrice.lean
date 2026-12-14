import BuyAtBulkTight.Solver.ExecutableMaskedPrice
import BuyAtBulkTight.Solver.ExecutableResidualOutput

set_option autoImplicit false

/-!
# Reading an exact price through the stored recovery pointer

The procedure loads the pointer from recoveryEnd-1, computes the two native
label-pair addresses, and calls the proved read-only masked-price routine.
The caller supplies only vertex indices and coefficient-cell addresses.
-/

namespace BuyAtBulkTight.Solver.ExecutableStoredPrice

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine

theorem value_le_magnitudes (M opening rental : ℕ) (x y : ℤ) :
    ExecutableMaskedPrice.value M opening rental x y ≤ x.natAbs + y.natAbs + rental := by
  by_cases active : opening < M
  · simp only [ExecutableMaskedPrice.value, active, ↓reduceIte, one_mul]
    unfold ExecutableMaskedPrice.excess
    have bound : (1 - ExecutableMaskedPrice.sign x) * x.natAbs +
        ExecutableMaskedPrice.sign y * y.natAbs ≤ x.natAbs + y.natAbs := by
      by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
        simp only [ExecutableMaskedPrice.sign, hx, hy, ↓reduceIte, Nat.sub_self,
          Nat.sub_zero, zero_mul, one_mul, zero_add, add_zero] <;> omega
    omega
  · simp only [ExecutableMaskedPrice.value, active, ↓reduceIte, zero_mul, Nat.zero_le]

/-- Arguments `[recoveryEnd, inputIndex, outputIndex, rentalCell, openingCell, M]`. -/
def body (priceCall : ℕ) : Stmt :=
  .assign 6 (.load (.bin .sub (.reg 0) (.const 1))) ;;
  .call 7 priceCall
    [.bin .add (.reg 6) (.bin .mul (.const 2) (.reg 1)),
      .bin .add (.reg 6) (.bin .mul (.const 2) (.reg 2)), .reg 3, .reg 4, .reg 5] ;;
  .ret (.reg 7)

def module (b : ℕ) : List Stmt := body (b + 1) :: ExecutableMaskedPrice.module

def program : Program := ⟨module 0⟩

def contract {n : ℕ} (w M opening rental : ℕ) (labels : Fin n → ℤ) (u v : Fin n) : Contract where
  pre args mem := ∃ recoveryEnd rentalCell openingCell,
    args = [recoveryEnd, u.val, v.val, rentalCell, openingCell, M] ∧ 0 < recoveryEnd ∧
    SignedTableAt mem (mem (recoveryEnd - 1)) labels ∧
    mem rentalCell = rental ∧ mem openingCell = opening ∧
    mem (recoveryEnd - 1) + 2 * n < 2 ^ w ∧
    (labels u).natAbs + (labels v).natAbs + rental < 2 ^ w ∧ opening < 2 ^ w ∧ 2 < 2 ^ w
  post _ mem returned mem' := returned = ExecutableMaskedPrice.value M opening rental (labels u) (labels v) ∧ mem' = mem
  cost _ _ := 250

theorem meetsContract {w b n : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (M opening rental : ℕ) (labels : Fin n → ℤ) (u v : Fin n) :
    MeetsContract w host b (contract w M opening rental labels u v) := by
  have priceCall := ExecutableMaskedPrice.meetsContract (w := w) (hasAt_tail installed)
    M opening rental (labels u) (labels v)
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨recoveryEnd, rentalCell, openingCell, rfl, positive, table, rentalAt, openingAt,
    labelSpace, operands, openingWord, smallWords⟩ := pre
  let pointer := mem (recoveryEnd - 1)
  have endWord : recoveryEnd < 2 ^ w := words recoveryEnd (by simp)
  have trailerWord : recoveryEnd - 1 < 2 ^ w := by omega
  have rentalCellWord : rentalCell < 2 ^ w := words rentalCell (by simp)
  have openingCellWord : openingCell < 2 ^ w := words openingCell (by simp)
  have MWord : M < 2 ^ w := words M (by simp)
  have uWord : u.val < 2 ^ w := words u.val (by simp)
  have vWord : v.val < 2 ^ w := words v.val (by simp)
  change pointer + 2 * n < 2 ^ w at labelSpace
  have uBound := u.isLt
  have vBound := v.isLt
  have pointerWord : pointer < 2 ^ w := by omega
  have twiceUWord : 2 * u.val < 2 ^ w := by omega
  have twiceVWord : 2 * v.val < 2 ^ w := by omega
  have inputWord : pointer + 2 * u.val < 2 ^ w := by omega
  have outputWord : pointer + 2 * v.val < 2 ^ w := by omega
  have pointerAt : mem (recoveryEnd - 1) = pointer := rfl
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := pointer) (by eval_expr) ?_
  refine runs_seq_call_le priceCall
    (vs := [pointer + 2 * u.val, pointer + 2 * v.val, rentalCell, openingCell, M])
    (by eval_expr) (by wram_words) ?_ ?_
  · exact ⟨pointer + 2 * u.val, pointer + 2 * v.val, rentalCell, openingCell, rfl,
      table u, table v, rentalAt, openingAt, by omega, by omega, operands, openingWord, by omega⟩
  · intro returned finalMemory finalPos post
    obtain ⟨returned_eq, memory_eq⟩ := post
    have returnedWord : returned < 2 ^ w := by
      rw [returned_eq]
      exact (value_le_magnitudes M opening rental (labels u) (labels v)).trans_lt operands
    refine runs_ret_le (v := returned) (by eval_expr) ⟨returned_eq, memory_eq⟩ ?_
    simp only [contract, ExecutableMaskedPrice.contract, Expr.size_reg, Expr.size_bin,
      Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
    norm_num

theorem program_meetsContract {n : ℕ} (w M opening rental : ℕ) (labels : Fin n → ℤ) (u v : Fin n) :
    MeetsContract w program 0 (contract w M opening rental labels u v) :=
  meetsContract (hasAt_self (module 0)) M opening rental labels u v

end BuyAtBulkTight.Solver.ExecutableStoredPrice

#print axioms BuyAtBulkTight.Solver.ExecutableStoredPrice.meetsContract
