import BuyAtBulkTight.Solver.ExecutableSavedCosts
import BuyAtBulkTight.Solver.ExecutableMinimumEntry

set_option autoImplicit false

/-! The whole-sweep postcondition supplies the exact physical input to
the final minimum program. Rental rows and request records are retained
by the sweep frame; buying fields come from the final opening array. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialSelection

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential
open ExecutableSequentialLoop ExecutableSequentialSweeps ExecutableCandidateCost
open ExecutableOrderedSplitLayout ExecutableOrderedResourceArcs

local instance selectionLayoutDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance selectionLayoutDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

theorem listAt_block {α : Type} (fields : α → List ℕ) (stride : ℕ)
    (length : ∀ value, (fields value).length = stride)
    {values : List α} {mem : ℕ → ℕ} {base : ℕ}
    (stored : ListAt mem base (values.flatMap fields)) (j : ℕ) (within : j < values.length) :
    ListAt mem (base + stride * j) (fields values[j]) := by
  induction values generalizing base j with
  | nil => simp at within
  | cons value values induction =>
      rw [List.flatMap_cons] at stored
      have parts : ListAt mem base (fields value) ∧
          ListAt mem (base + (fields value).length) (values.flatMap fields) := listAt_append.mp stored
      obtain ⟨head, tail⟩ := parts
      cases j with
      | zero => simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using head
      | succ j =>
          have tail' : ListAt mem (base + stride) (values.flatMap fields) := by
            simpa only [length] using tail
          have next := induction tail' j (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within)
          simpa only [List.getElem_cons_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_comm stride (stride * j)] using next

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (darts rentals : Fin h → ℕ)
local instance selectionLayoutPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

theorem records_buying {x : GridOpening (Fin n) c} {row : Fin n → ℤ}
    {coefficient : ℕ} {mem : ℕ → ℕ}
    (stored : ListAt mem coefficient (inputWords (family.records c x row))) (v : Fin n) :
    mem (coefficient + 3 * v.val + 1) = (family.buying v).toNat := by
  have block := listAt_block VertexRecord.words 3 (by intro vertex; simp [VertexRecord.words])
    stored v.val (by simpa only [records_length] using v.isLt)
  have read := block 1 (by simp [VertexRecord.words])
  simpa [Family.records, vertexRecords, vertexRecord, VertexRecord.words] using read

theorem records_rental {flowTable records : ℕ} {mem : ℕ → ℕ}
    (stored : ListAt mem records (tableWords family (ExecutableSavedSweep.entries darts rentals flowTable)))
    (i : Fin h) : mem (records + 6 * i.val + 4) = rentals i := by
  have count : (ExecutableSavedSweep.entries darts rentals flowTable).length = h := List.length_ofFn
  have block := listAt_block (Entry.words family) 6 (by intro entry; simp [Entry.words])
    stored i.val (by simpa only [count] using i.isLt)
  have read := block 4 (by simp [Entry.words])
  simpa [ExecutableSavedSweep.entries, schedule, Entry.words] using read

/-- This derives the selector precondition from the actual sweep call,
without a second memory model or an externally supplied score array. -/
theorem selector_pre {B K w guard limit flowTable T coefficient records savedTable heap returned : ℕ}
    {row : Fin n → ℤ} {before after : ℕ → ℕ}
    (pre : (ExecutableSequentialSweeps.contract family c solver coins darts rentals
      B K w guard limit flowTable T (GridOpening.initial c) row).pre
      [coefficient, n, records, h, c.denominator, K, flowTable, savedTable, T, heap] before)
    (post : (ExecutableSequentialSweeps.contract family c solver coins darts rentals
      B K w guard limit flowTable T (GridOpening.initial c) row).post
      [coefficient, n, records, h, c.denominator, K, flowTable, savedTable, T, heap] before returned after)
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (scalar : scalarBound n h c.denominator B < 2 ^ w) :
    (ExecutableMinimumEntry.contract w h n
      (ExecutableSavedCosts.candidates family rentals savedTable T after)).pre
      [savedTable, T, records, h, n,
        ExecutableSequentialSweeps.coefficientBase coefficient returned n h T] after := by
  obtain ⟨coef, table, saved, oldHeap, arguments, loopPre, flowBefore, savedBefore,
    _, _, _⟩ := pre
  have coefEq : coefficient = coef := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) arguments
  have recordsEq : records = table := by simpa using congrArg (fun xs : List ℕ => xs.getD 2 0) arguments
  have savedEq : savedTable = saved := by simpa using congrArg (fun xs : List ℕ => xs.getD 7 0) arguments
  have heapEq : heap = oldHeap := by simpa using congrArg (fun xs : List ℕ => xs.getD 9 0) arguments
  subst coef
  subst table
  subst saved
  subst oldHeap
  obtain ⟨coef, table, oldHeap, loopArguments, coefficientLower, coefficientBefore, _,
    recordsLower, recordsBefore, recordsAt, _, _, _, smallWords, data, _, _⟩ := loopPre
  have coefEq : coefficient = coef := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) loopArguments
  have recordsEq : records = table := by simpa using congrArg (fun xs : List ℕ => xs.getD 2 0) loopArguments
  have heapEq : heap = oldHeap := by simpa using congrArg (fun xs : List ℕ => xs.getD 6 0) loopArguments
  subst coef
  subst table
  subst oldHeap
  have count : (ExecutableSavedSweep.entries darts rentals flowTable).length = h := List.length_ofFn
  rw [count] at recordsBefore
  obtain ⟨growth, _, returnedWord, _, coefficientEnd, coefficientAt, snapshots, _, frame⟩ := post
  change heap ≤ returned at growth
  change ∀ address < heap, (∀ i : Fin h, address ≠ flowTable + i.val) →
    (address < savedTable ∨ savedTable + T ≤ address) → after address = before address at frame
  have guardBefore : guard ≤ heap := by omega
  have retained : ∀ address, guard ≤ address → address < heap → after address = before address := by
    intro address lower upper
    exact frame address upper (fun i => by have within := i.isLt; omega) (Or.inr (by omega))
  have rentalPointers : ∀ i : Fin h, after (records + 6 * i.val + 4) = rentals i := by
    intro i
    rw [retained _ (by omega) (by have within := i.isLt; omega)]
    exact records_rental family darts rentals recordsAt i
  have rentalData : ∀ i : Fin h, rentals i + n ≤ returned ∧
      ListAt after (rentals i) (List.ofFn (fun v => (family.rental i v).toNat)) := by
    intro i
    let entry : Entry h := ⟨i, darts i, rentals i, flowTable + i.val⟩
    have member : entry ∈ ExecutableSavedSweep.entries darts rentals flowTable :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    have moved := (data entry member).preserve family growth retained
    obtain ⟨_, _, _, _, endBound, rowAt, _⟩ := moved
    exact ⟨endBound, rowAt⟩
  have buyingAt := records_buying family c coefficientAt
  refine ⟨savedTable, records, ExecutableSequentialSweeps.coefficientBase coefficient returned n h T,
    by rw [ExecutableSavedCosts.candidates_length],
    ExecutableSavedCosts.candidates_at family rentals savedTable T after, ?_, ?_, ?_, ?_, smallWords⟩
  · exact ExecutableSavedCosts.candidates_stored family c solver coins B w rentals (t := 0)
      snapshots buying rental rentalPointers (fun i => (rentalData i).2)
      (fun i => (rentalData i).1) buyingAt returnedWord scalar
  · rw [ExecutableSavedCosts.candidates_length]
    omega
  · omega
  · exact coefficientEnd.trans_lt returnedWord

end BuyAtBulkTight.Solver.ExecutableSequentialSelection

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.selector_pre
