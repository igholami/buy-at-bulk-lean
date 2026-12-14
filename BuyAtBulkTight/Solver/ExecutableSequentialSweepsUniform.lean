import BuyAtBulkTight.Solver.ExecutableSequentialSweeps

set_option autoImplicit false

/-! A single word/storage envelope for the actual outer sweep program.
The envelope covers every request-specific network, including all scalar
and transient allocation bounds already proved for that request. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialSweeps

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential ExecutableSequentialLoop

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (darts rentals : Fin h → ℕ)

def heapLimit (B flowTable heap T : ℕ) : ℕ :=
  heap + allocation family c solver B (ExecutableSavedSweep.entries darts rentals flowTable) * T +
    allocations family c solver B (ExecutableSavedSweep.entries darts rentals flowTable)

def wordEnvelope (B K limit : ℕ) : ℕ :=
  10 + limit + discountScalar c.denominator K B +
    ∑ i : Fin h, ExecutableOrderedStep.storageBound solver.wordConstant n (family.dartCount i)
      c.denominator K B (limit + 3 * n)

def hostWidth (B K limit : ℕ) : ℕ := Nat.log 2 (wordEnvelope family c solver B K limit) + 1

theorem envelope_fits (B K limit : ℕ) :
    wordEnvelope family c solver B K limit < 2 ^ hostWidth family c solver B K limit :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem uniform_words (B K limit : ℕ) :
    limit < 2 ^ hostWidth family c solver B K limit ∧
    6 < 2 ^ hostWidth family c solver B K limit ∧
    discountScalar c.denominator K B < 2 ^ hostWidth family c solver B K limit ∧
    ∀ i : Fin h, ExecutableOrderedStep.storageBound solver.wordConstant n (family.dartCount i)
      c.denominator K B (limit + 3 * n) < 2 ^ hostWidth family c solver B K limit := by
  have bound := envelope_fits family c solver B K limit
  dsimp only [wordEnvelope] at bound
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i
  have single := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin h))) => Nat.zero_le
      (ExecutableOrderedStep.storageBound solver.wordConstant n (family.dartCount j)
        c.denominator K B (limit + 3 * n))) (Finset.mem_univ i)
  omega

theorem heapLimit_covers (B flowTable heap T : ℕ) :
    heap + allocation family c solver B (ExecutableSavedSweep.entries darts rentals flowTable) * T ≤
      heapLimit family c solver darts rentals B flowTable heap T ∧
    heap + allocations family c solver B (ExecutableSavedSweep.entries darts rentals flowTable) ≤
      heapLimit family c solver darts rentals B flowTable heap T := by
  unfold heapLimit
  omega

theorem argument_words {B K w guard limit flowTable T : ℕ} {x : GridOpening (Fin n) c}
    {row : Fin n → ℤ} {args : List ℕ} {mem : ℕ → ℕ}
    (pre : (contract family c solver coins darts rentals B K w guard limit flowTable T x row).pre args mem) :
    ∀ value ∈ args, value < 2 ^ w := by
  obtain ⟨coefficient, table, savedTable, heap, rfl, loopPre, flowBefore, savedBefore, _, _, scalar⟩ := pre
  obtain ⟨coef, tab, oldHeap, arguments, coefficientLower, coefficientBefore, _, tableLower,
    tableBefore, _, _, allocated, limitWord, _, _, _, _⟩ := loopPre
  have coefficientEq : coefficient = coef := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) arguments
  have tableEq : table = tab := by simpa using congrArg (fun xs : List ℕ => xs.getD 2 0) arguments
  have heapEq : heap = oldHeap := by simpa using congrArg (fun xs : List ℕ => xs.getD 6 0) arguments
  subst coef
  subst tab
  subst oldHeap
  dsimp only [discountScalar] at scalar
  intro value member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem program_meetsContract (B K w guard limit flowTable : ℕ) (requests : 0 < h)
    (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (T : ℕ) (x : GridOpening (Fin n) c) (row : Fin n → ℤ) (rowBound : ∀ v, (row v).natAbs ≤ B) :
    MeetsContract w (program solver) 0
      (contract family c solver coins darts rentals B K w guard limit flowTable T x row) :=
  meetsContract family c solver coins darts rentals (hasAt_self (module solver 0)) B K guard limit flowTable
    requests positive eta buying rental T x row rowBound

end BuyAtBulkTight.Solver.ExecutableSequentialSweeps

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSweeps.uniform_words
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSweeps.program_meetsContract
