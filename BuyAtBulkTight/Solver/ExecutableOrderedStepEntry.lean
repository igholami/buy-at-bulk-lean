import BuyAtBulkTight.Solver.ExecutableOrderedStep

set_option autoImplicit false

/-! The uniform step precondition also bounds every entry argument. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedStep

open WordRAM MinCostFlow.Scaling.Machine ExecutableOrderedResponse ExecutableOrderedStorage

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance stepEntryDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance stepEntryDecidableRel : DecidableRel G.Adj := Classical.decRel _

theorem argument_words {B K w : ℕ} {args : List ℕ} {mem : ℕ → ℕ}
    (pre : (contract dartOrder input solver coins B K w).pre args mem) :
    ∀ value ∈ args, value < 2 ^ w := by
  obtain ⟨coefficient, directed, heap, rfl, _, coefficientBefore, _, directedBefore, _, space⟩ := pre
  have originalSpace : ExecutableOrderedStorage.storageBound solver.wordConstant n d input.M B heap < 2 ^ w := by
    dsimp only [storageBound] at space
    omega
  have heapWord := (heap_le_storage solver.wordConstant n d input.M B heap).trans_lt originalSpace
  have scalarWord : scalarBound n d input.M B < 2 ^ w := by
    exact lt_of_le_of_lt (by unfold ExecutableOrderedStorage.storageBound; omega) originalSpace
  have updateWord : updateScalar input.M K B < 2 ^ w := by dsimp only [storageBound] at space; omega
  have source := input.source.isLt
  have target := input.target.isLt
  dsimp only [scalarBound] at scalarWord
  dsimp only [updateScalar] at updateWord
  intro value member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end BuyAtBulkTight.Solver.ExecutableOrderedStep

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStep.argument_words
