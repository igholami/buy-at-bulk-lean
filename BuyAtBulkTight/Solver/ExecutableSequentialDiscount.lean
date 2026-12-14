import BuyAtBulkTight.Solver.ExecutableSequentialArrays

set_option autoImplicit false

/-! The already proved linear discount procedure, with the precise
outer-state and fresh-heap postcondition needed between actual sweeps. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialDiscount

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential ExecutableOrderedResourceArcs

variable {n h : ℕ} (family : Family n h) (c : Parameters)

def contract (B K w : ℕ) (x : GridOpening (Fin n) c) (row : Fin n → ℤ) : Contract where
  pre args mem := ∃ coefficient heap,
    args = [coefficient, n, K, heap] ∧
    ListAt mem coefficient (inputWords (family.records c x row)) ∧ coefficient + 3 * n ≤ heap ∧
    ZeroFrom mem heap ∧ heap + 3 * n < 2 ^ w ∧ discountScalar c.denominator K B < 2 ^ w
  post args before returned after := returned = args.getD 3 0 + 3 * n ∧ returned < 2 ^ w ∧
    ListAt after (args.getD 3 0) (inputWords (family.records c (x.discounted c) row)) ∧
    ZeroFrom after returned ∧ ∀ address < args.getD 3 0, after address = before address
  cost _ _ := 500 * n + 20

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (ExecutableDiscountArray.module b))
    (B K : ℕ) (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (x : GridOpening (Fin n) c) (row : Fin n → ℤ)
    (buying : ∀ v, (family.buying v).natAbs ≤ B) (rental : ∀ v, (row v).natAbs ≤ B) :
    MeetsContract w host b (contract family c B K w x row) := by
  have original := ExecutableDiscountArray.meetsContract (w := w) installed K (family.records c x row)
  intro args mem pos coins words pre
  obtain ⟨coefficient, heap, rfl, coefficientAt, before, fresh, space, scalar⟩ := pre
  have count : (family.records c x row).length = n := records_length family c x row
  have oldPre : (ExecutableDiscountArray.contract w K (family.records c x row)).pre
      [coefficient, n, K, heap] mem := by
    refine ⟨coefficient, heap, by rw [count], coefficientAt, by rwa [count], by rwa [count], ?_, ?_⟩
    · dsimp only [discountScalar] at scalar
      omega
    · exact discount_fits family c x row B K w buying rental scalar
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := original _ mem pos coins words oldPre
  change outcome.value = heap + 3 * (family.records c x row).length ∧
    ListAt finalState.mem heap (ExecutableDiscountArray.outputWords K (family.records c x row)) ∧
    (∀ address, address < heap ∨ heap + 3 * (family.records c x row).length ≤ address →
      finalState.mem address = mem address) at post
  rw [count, discount_output family c positive eta x row] at post
  obtain ⟨returnedEq, discountedAt, frame⟩ := post
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, ?_⟩
  · refine ⟨returnedEq, by omega, discountedAt, ?_, fun address below => frame address (Or.inl below)⟩
    intro address after
    change outcome.value ≤ address at after
    rw [frame address (Or.inr (by omega))]
    exact fresh address (by omega)
  · simpa only [contract, ExecutableDiscountArray.contract, count] using bound

end BuyAtBulkTight.Solver.ExecutableSequentialDiscount

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialDiscount.meetsContract
