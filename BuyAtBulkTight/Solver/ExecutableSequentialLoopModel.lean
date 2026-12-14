import BuyAtBulkTight.Solver.ExecutableSequentialRequest

set_option autoImplicit false

/-! Physical request records and the exact state/flow representation used
by the fixed outer request loop. Array pointers are explicit input words. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialLoop

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse
open ExecutableSequential ExecutableOrderedSplitLayout ExecutableOrderedResourceArcs

local instance loopModelDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance loopModelDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

structure Entry (h : ℕ) where
  index : Fin h
  darts : ℕ
  rentals : ℕ
  flowCell : ℕ

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

local instance loopModelPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

/-- The logical request index is represented by its explicit physical
fields; no finite-type enumeration is executed by the loop. -/
def Entry.words (entry : Entry h) : List ℕ :=
  [entry.darts, family.dartCount entry.index, (family.source entry.index).val,
    (family.target entry.index).val, entry.rentals, entry.flowCell]

def tableWords (entries : List (Entry h)) : List ℕ := entries.flatMap (Entry.words family)

theorem tableWords_length (entries : List (Entry h)) : (tableWords family entries).length = 6 * entries.length := by
  induction entries with
  | nil => rfl
  | cons entry entries induction =>
      simp only [tableWords, List.flatMap_cons, List.length_append, Entry.words, List.length_cons, List.length_nil] at *
      omega

def Entry.DataAt (entry : Entry h) (guard heap : ℕ) (mem : ℕ → ℕ) : Prop :=
  guard ≤ entry.darts ∧ entry.darts + 2 * family.dartCount entry.index ≤ heap ∧
  ListAt mem entry.darts (ExecutableOrderedTransitArcs.inputWords
    (dartRecords (family.graphs entry.index) (family.dartOrder entry.index))) ∧
  guard ≤ entry.rentals ∧ entry.rentals + n ≤ heap ∧
  ListAt mem entry.rentals (List.ofFn (fun v => (family.rental entry.index v).toNat)) ∧
  entry.flowCell < guard

theorem Entry.DataAt.preserve {entry : Entry h} {guard heap nextHeap : ℕ} {before after : ℕ → ℕ}
    (data : entry.DataAt family guard heap before) (growth : heap ≤ nextHeap)
    (frame : ∀ address, guard ≤ address → address < heap → after address = before address) :
    entry.DataAt family guard nextHeap after := by
  obtain ⟨dartsLower, dartsUpper, dartsAt, rentalLower, rentalUpper, rentalAt, flowLower⟩ := data
  refine ⟨dartsLower, dartsUpper.trans growth, ?_, rentalLower, rentalUpper.trans growth, ?_, flowLower⟩
  · intro k within
    have length : (ExecutableOrderedTransitArcs.inputWords
        (dartRecords (family.graphs entry.index) (family.dartOrder entry.index))).length =
        2 * family.dartCount entry.index := by
      rw [ExecutableOrderedTransitArcs.inputWords_length, dartRecords_length]
    rw [frame _ (by omega) (by rw [length] at within; omega)]
    exact dartsAt k within
  · intro k within
    rw [frame _ (by omega) (by rw [List.length_ofFn] at within; omega)]
    exact rentalAt k within

def nextState (entry : Entry h) (x : GridOpening (Fin n) c) : GridOpening (Fin n) c :=
  family.system.nextOpening c (family.oracle c.denominator c.positive solver coins) entry.index x

def finalState (x : GridOpening (Fin n) c) : List (Entry h) → GridOpening (Fin n) c
  | [] => x
  | entry :: entries => finalState (nextState family c solver coins entry x) entries

def finalRow (row : Fin n → ℤ) : List (Entry h) → Fin n → ℤ
  | [] => row
  | entry :: entries => finalRow (family.rental entry.index) entries

def FlowAt (entry : Entry h) (x : GridOpening (Fin n) c) (lower upper : ℕ) (mem : ℕ → ℕ) : Prop :=
  lower ≤ mem entry.flowCell ∧ mem entry.flowCell + (2 * n + family.dartCount entry.index) ≤ upper ∧
  ∀ a : SplitArc (family.graphs entry.index),
    (mem (mem entry.flowCell +
      (ExecutableSplitNumbering.arcNumber (family.graphs entry.index) (family.dartOrder entry.index) a).val) : ℤ) =
      (decodedFirst (family.dartOrder entry.index) (family.gridRequest c entry.index x) solver coins).flow a

def FlowsAt (x : GridOpening (Fin n) c) (lower upper : ℕ) (mem : ℕ → ℕ) : List (Entry h) → Prop
  | [] => True
  | entry :: entries => FlowAt family c solver coins entry x lower upper mem ∧
      FlowsAt (nextState family c solver coins entry x) lower upper mem entries

theorem FlowsAt.weaken {x : GridOpening (Fin n) c} {lower lower' upper upper' : ℕ}
    {mem : ℕ → ℕ} {entries : List (Entry h)}
    (stored : FlowsAt family c solver coins x lower upper mem entries)
    (low : lower' ≤ lower) (high : upper ≤ upper') :
    FlowsAt family c solver coins x lower' upper' mem entries := by
  induction entries generalizing x with
  | nil => trivial
  | cons entry entries induction =>
      obtain ⟨⟨bound, endBound, read⟩, tail⟩ := stored
      exact ⟨⟨low.trans bound, endBound.trans high, read⟩, induction tail⟩

theorem FlowAt.preserve {entry : Entry h} {x : GridOpening (Fin n) c} {lower upper : ℕ}
    {before after : ℕ → ℕ} (stored : FlowAt family c solver coins entry x lower upper before)
    (table : after entry.flowCell = before entry.flowCell)
    (frame : ∀ address, lower ≤ address → address < upper → after address = before address) :
    FlowAt family c solver coins entry x lower upper after := by
  obtain ⟨bound, endBound, read⟩ := stored
  refine ⟨by simpa only [table] using bound, by simpa only [table] using endBound, ?_⟩
  intro a
  have within := (ExecutableSplitNumbering.arcNumber (family.graphs entry.index) (family.dartOrder entry.index) a).isLt
  rw [table, frame _ (by omega) (by omega)]
  exact read a

theorem finalEnd_offset (constant n d M B heap : ℕ) :
    ExecutableOrderedStorage.finalEnd constant n d M B heap =
      heap + ExecutableOrderedStorage.finalEnd constant n d M B 0 := by
  unfold ExecutableOrderedStorage.finalEnd ExecutableOrderedStorage.secondInputEnd
    ExecutableOrderedStorage.firstArrayEnd ExecutableOrderedStorage.firstInputEnd ExecutableOrderedRequest.splitEnd
  omega

theorem stepStorage_mono (constant n d M K B : ℕ) {heap next : ℕ} (growth : heap ≤ next) :
    ExecutableOrderedStep.storageBound constant n d M K B heap ≤
      ExecutableOrderedStep.storageBound constant n d M K B next := by
  unfold ExecutableOrderedStep.storageBound ExecutableOrderedStorage.storageBound
    ExecutableOrderedStorage.finalEnd ExecutableOrderedStorage.secondInputEnd
    ExecutableOrderedStorage.firstArrayEnd ExecutableOrderedStorage.firstInputEnd ExecutableOrderedRequest.splitEnd
  omega

/-- This additive allocation increment, rather than the looser storage
envelope, is accumulated across actual calls. -/
def allocation (B : ℕ) (entry : Entry h) : ℕ :=
  ExecutableOrderedStorage.finalEnd solver.wordConstant n (family.dartCount entry.index) c.denominator B 0 + 6 * n

def allocations (B : ℕ) (entries : List (Entry h)) : ℕ := (entries.map (allocation family c solver B)).sum

theorem request_allocation (B : ℕ) (entry : Entry h) (heap : ℕ) :
    ExecutableOrderedStorage.finalEnd solver.wordConstant n (family.dartCount entry.index) c.denominator B
      (heap + 3 * n) + 3 * n = heap + allocation family c solver B entry := by
  rw [finalEnd_offset]
  dsimp only [allocation]
  omega

def instructionBound (B : ℕ) : List (Entry h) → ℕ
  | [] => 40
  | entry :: entries =>
      ExecutableOrderedStorage.instructionBound solver n (family.dartCount entry.index) c.denominator B +
        950 * n + 600 + instructionBound B entries + 250

end BuyAtBulkTight.Solver.ExecutableSequentialLoop

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialLoop.FlowAt.preserve
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialLoop.finalEnd_offset
