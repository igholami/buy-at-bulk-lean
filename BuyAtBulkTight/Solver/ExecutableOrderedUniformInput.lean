import BuyAtBulkTight.Solver.ExecutableOrderedStorage

set_option autoImplicit false

/-!
# Complete request execution from stored original arrays

The only memory premises are the retained coefficient triples, the given
ordered directed endpoints, their placement below the heap, and fresh
memory above it. One uniform storage inequality discharges every internal
word and allocation condition. An explicit logarithmic width satisfies
that inequality.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedStorage

open WordRAM MinCostFlow.Scaling.Machine
open Sequential ExecutableOrderedResponse ExecutableOrderedRequest ExecutableOrderedSplitLayout

/-- A uniform width chosen from the concrete allocation envelope. -/
def hostWidth (constant n d M B heap : ℕ) : ℕ :=
  Nat.log 2 (storageBound constant n d M B heap) + 1

theorem storage_fits (constant n d M B heap : ℕ) :
    storageBound constant n d M B heap < 2 ^ hostWidth constant n d M B heap :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem hostWidth_positive (constant n d M B heap : ℕ) :
    0 < hostWidth constant n d M B heap := Nat.succ_pos _

theorem heap_le_storage (constant n d M B heap : ℕ) :
    heap ≤ storageBound constant n d M B heap := by
  dsimp only [storageBound, finalEnd, secondInputEnd, firstArrayEnd, firstInputEnd, splitEnd]
  omega

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

def arraysPre (B w : ℕ) (args : List ℕ) (mem : ℕ → ℕ) : Prop := ∃ coefficient directed heap,
  args = [coefficient, n, directed, d, input.source.val, input.target.val, input.M, heap] ∧
  ListAt mem coefficient (ExecutableOrderedResourceArcs.inputWords
    (vertexRecords input.M input.opening input.buying input.rental)) ∧
  coefficient + 3 * n ≤ heap ∧
  ListAt mem directed (ExecutableOrderedTransitArcs.inputWords (dartRecords G dartOrder)) ∧
  directed + 2 * d ≤ heap ∧ ZeroFrom mem heap ∧
  storageBound solver.wordConstant n d input.M B heap < 2 ^ w

theorem opening_bound (v : Fin n) : openingUnits input.M input.opening v ≤ 2 * input.M := by
  have bound := (splitCapacity_bounds_for_perturbation G input.positive input.opening input.grid input.cap
    (.inl (v, false))).2
  change (openingUnits input.M input.opening v : ℤ) ≤ 2 * input.M at bound
  exact_mod_cast bound

/-- All caller argument words are covered by the same memory envelope. -/
theorem argument_words {B w : ℕ} {args : List ℕ} {mem : ℕ → ℕ}
    (pre : arraysPre dartOrder input solver B w args mem) : ∀ value ∈ args, value < 2 ^ w := by
  obtain ⟨coefficient, directed, heap, rfl, _, coefficientBefore, _, directedBefore, _, space⟩ := pre
  have heapWord := (heap_le_storage solver.wordConstant n d input.M B heap).trans_lt space
  have scalarWord : scalarBound n d input.M B < 2 ^ w := by
    exact lt_of_le_of_lt (by unfold storageBound; omega) space
  have source := input.source.isLt
  have target := input.target.isLt
  dsimp only [scalarBound] at scalarWord
  intro value member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The complete physical precondition follows from the actual input
arrays and the uniform scalar/allocation estimate. -/
theorem pre_of_arrays (B w : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) {args : List ℕ} {mem : ℕ → ℕ}
    (pre : arraysPre dartOrder input solver B w args mem) :
    (ExecutableOrderedRequest.contract dartOrder input solver coins w (2 * B)).pre args mem := by
  obtain ⟨coefficient, directed, heap, rfl, coefficientAt, coefficientBefore, directedAt,
    directedBefore, fresh, space⟩ := pre
  have scalarWord : scalarBound n d input.M B < 2 ^ w := by
    exact lt_of_le_of_lt (by unfold storageBound; omega) space
  have splitWord : splitEnd n d heap < 2 ^ w := by
    apply lt_of_le_of_lt _ space
    dsimp only [storageBound, finalEnd, secondInputEnd, firstArrayEnd, firstInputEnd]
    omega
  refine ⟨coefficient, directed, heap, rfl, ?_,
    budget dartOrder input solver coins B w coefficient heap hb ha space⟩
  refine ⟨coefficient, directed, heap, ?_⟩
  simp only [vertexRecords_length, dartRecords_length]
  refine ⟨True.intro, coefficientAt, coefficientBefore, directedAt, directedBefore, splitWord, ?_, ?_, ?_, ?_, ?_, fresh⟩
  · dsimp only [scalarBound] at scalarWord; omega
  · dsimp only [scalarBound] at scalarWord; omega
  · intro value member
    obtain ⟨vertex, vertexMember, field⟩ := List.mem_flatMap.mp member
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp vertexMember
    have opening := opening_bound input v
    have buying : (input.buying v).toNat ≤ B := by have bound := hb v; omega
    have rental : (input.rental v).toNat ≤ B := by have bound := ha v; omega
    simp only [vertexRecord, ExecutableOrderedResourceArcs.VertexRecord.words,
      List.mem_cons, List.not_mem_nil, or_false] at field
    dsimp only [scalarBound] at scalarWord
    rcases field with rfl | rfl | rfl <;> omega
  · intro vertex member
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
    have buying : (input.buying v).toNat ≤ B := by have bound := hb v; omega
    have rental : (input.rental v).toNat ≤ B := by have bound := ha v; omega
    change (input.rental v).toNat + (input.buying v).toNat < 2 ^ w
    dsimp only [scalarBound] at scalarWord
    omega
  · intro dart member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact ⟨(dartOrder.symm i).fst.isLt, (dartOrder.symm i).snd.isLt⟩

/-- The fixed complete request program, now with only original-array
layout premises and the uniform memory bound. Its public output identifies
both actual flow coordinates and the complete returned masked-price array. -/
theorem array_contract (B w : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    MeetsContract w (ExecutableOrderedRequest.program solver) 0
      { pre := arraysPre dartOrder input solver B w
        post := fun args before returned after =>
          Output dartOrder input solver coins w (args.getD 7 0) returned before after
        cost := (ExecutableOrderedRequest.contract dartOrder input solver coins w (2 * B)).cost } := by
  have original := ExecutableOrderedRequest.output_contract dartOrder input solver coins w (2 * B)
  intro args mem pos hostCoins words pre
  exact original args mem pos hostCoins words (pre_of_arrays dartOrder input solver coins B w hb ha pre)

end BuyAtBulkTight.Solver.ExecutableOrderedStorage

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStorage.pre_of_arrays
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStorage.array_contract
