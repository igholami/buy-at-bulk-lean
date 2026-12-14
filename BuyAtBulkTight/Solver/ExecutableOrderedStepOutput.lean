import BuyAtBulkTight.Solver.ExecutableOrderedStep

set_option autoImplicit false

/-! Reading the actual final arrays identifies the same returned response
and its exact integer opening update. No alternative flow or price is
selected by these readback theorems. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedStep

open WordRAM MinCostFlow.Scaling.Machine Sequential
open ExecutableOrderedResponse ExecutableOrderedSplitLayout

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance stepOutputDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance stepOutputDecidableRel : DecidableRel G.Adj := Classical.decRel _
local instance stepOutputPaths : Nonempty (G.Path input.source input.target) := ⟨input.path⟩

theorem read_next_records {K address : ℕ} {mem : ℕ → ℕ}
    (stored : ListAt mem address (ExecutableOrderedResourceArcs.inputWords
      (nextRecords dartOrder input solver coins K))) (v : Fin n) :
    mem (address + 3 * v.val) = nextNumerator dartOrder input solver coins K v := by
  have within : v.val < (nextRecords dartOrder input solver coins K).length := by
    simpa only [nextRecords, List.length_ofFn] using v.isLt
  have record := ExecutableOrderedQueryLayout.coefficient_get
    (nextRecords dartOrder input solver coins K) v.val within (0 : Fin 3)
  have entry := stored (3 * v.val) (by
    rw [ExecutableOrderedResourceArcs.inputWords_length]
    omega)
  refine entry.trans ?_
  simpa only [Nat.add_zero, Fin.val_zero, nextRecords, List.getElem_ofFn,
    ExecutableOrderedResourceArcs.VertexRecord.words, List.getElem_cons_zero] using record

/-- The next array starts exactly three words per original vertex before
the returned heap pointer. -/
theorem opening_cell {B K w heap returned : ℕ} {before after : ℕ → ℕ}
    (post : Output dartOrder input solver coins B K w heap returned before after) (v : Fin n) :
    after (returned - 3 * n + 3 * v.val) = nextNumerator dartOrder input solver coins K v := by
  obtain ⟨requestEnd, requestMemory, requestPost, lower, upper, returned_eq, _, stored, _⟩ := post
  have base : returned - 3 * n = requestEnd := by omega
  rw [base]
  exact read_next_records dartOrder input solver coins stored v

/-- The original returned price array remains immediately before the new
triples. Its cells are the exact price used by the update scan. -/
theorem price_cell {B K w heap returned : ℕ} {before after : ℕ → ℕ}
    (post : Output dartOrder input solver coins B K w heap returned before after) (v : Fin n) :
    after (returned - 4 * n + v.val) = (price dartOrder input solver coins v).toNat := by
  obtain ⟨requestEnd, requestMemory, requestPost, lower, upper, returned_eq, _, _, stored, _⟩ := post
  have countBefore : n ≤ requestEnd := by
    dsimp only [ExecutableOrderedRequest.splitEnd] at lower
    omega
  have base : returned - 4 * n = requestEnd - n := by omega
  have entry := stored v.val (by simpa only [List.length_ofFn] using v.isLt)
  rw [base]
  simpa only [List.getElem_ofFn] using entry

/-- Reading the stored natural price gives exactly the sequential response
price, including the saturation mask. -/
theorem stored_price {B K w heap returned : ℕ} {before after : ℕ → ℕ}
    (post : Output dartOrder input solver coins B K w heap returned before after) (v : Fin n) :
    (after (returned - 4 * n + v.val) : ℝ) = (response dartOrder input solver coins).price v := by
  rw [price_cell dartOrder input solver coins post v, response_price]
  exact_mod_cast Int.toNat_of_nonneg (price_nonnegative dartOrder input solver coins v)

/-- The final stored numerator realizes the actual sequential update with
that same response. -/
theorem stored_update {B K w heap returned : ℕ} {before after : ℕ → ℕ}
    (positive : 0 < K) (post : Output dartOrder input solver coins B K w heap returned before after)
    (v : Fin n) :
    (after (returned - 3 * n + 3 * v.val) : ℝ) / input.M =
      update input.M (1 / (K : ℝ)) (input.opening v)
        ((response dartOrder input solver coins).price v / input.system.buying v) := by
  rw [opening_cell dartOrder input solver coins post v]
  exact (next_numerator_exact dartOrder input solver coins positive v).symm

end BuyAtBulkTight.Solver.ExecutableOrderedStep

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStep.opening_cell
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStep.stored_price
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStep.stored_update
