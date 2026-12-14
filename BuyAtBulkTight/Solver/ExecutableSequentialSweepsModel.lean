import BuyAtBulkTight.Solver.ExecutableSavedSweep
import BuyAtBulkTight.Solver.ExecutableSequentialDiscount

set_option autoImplicit false

/-! Representation and refinement predicates for the outer sweep loop.
Saved candidates refer to the pointer tables actually written by sweeps;
the last completed sweep is not discounted. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialSweeps

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse
open ExecutableSequential ExecutableSequentialLoop

local instance sweepsModelDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance sweepsModelDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance sweepsModelPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def finish (x : GridOpening (Fin n) c) : GridOpening (Fin n) c :=
  family.system.finish c (family.oracle c.denominator c.positive solver coins) x

def next (x : GridOpening (Fin n) c) : GridOpening (Fin n) c :=
  (finish family c solver coins x).discounted c

def finalOpening (x : GridOpening (Fin n) c) : ℕ → GridOpening (Fin n) c
  | 0 => x
  | T + 1 => if T = 0 then finish family c solver coins x
      else finalOpening (next family c solver coins x) T

def rowAfter (entries : List (Entry h)) (row : Fin n → ℤ) : ℕ → Fin n → ℤ
  | 0 => row
  | T + 1 => rowAfter entries (finalRow family row entries) T

theorem finalRow_bound (B : ℕ) (row : Fin n → ℤ) (entries : List (Entry h))
    (initial : ∀ v, (row v).natAbs ≤ B) (rental : ∀ i v, (family.rental i v).natAbs ≤ B) :
    ∀ v, (finalRow family row entries v).natAbs ≤ B := by
  induction entries generalizing row with
  | nil => exact initial
  | cons entry entries induction => exact induction (family.rental entry.index) (rental entry.index)

def SavedAt (x : GridOpening (Fin n) c) (lower upper cell : ℕ) (mem : ℕ → ℕ) : Prop :=
  lower ≤ mem cell ∧ mem cell + h ≤ upper ∧ Snapshot family c solver coins x lower upper (mem cell) mem

def SavedRange (x : GridOpening (Fin n) c) (lower upper base : ℕ) (mem : ℕ → ℕ) : ℕ → Prop
  | 0 => True
  | T + 1 => SavedAt family c solver coins x lower upper base mem ∧
      SavedRange (next family c solver coins x) lower upper (base + 1) mem T

theorem SavedAt.weaken {x : GridOpening (Fin n) c} {lower lower' upper upper' cell : ℕ} {mem : ℕ → ℕ}
    (stored : SavedAt family c solver coins x lower upper cell mem)
    (low : lower' ≤ lower) (high : upper ≤ upper') :
    SavedAt family c solver coins x lower' upper' cell mem := by
  obtain ⟨tableLower, tableUpper, snapshot⟩ := stored
  refine ⟨low.trans tableLower, tableUpper.trans high, ?_⟩
  intro i
  exact ⟨low.trans (snapshot i).1, (snapshot i).2.1.trans high, (snapshot i).2.2⟩

theorem SavedRange.weaken {x : GridOpening (Fin n) c} {lower lower' upper upper' base T : ℕ} {mem : ℕ → ℕ}
    (stored : SavedRange family c solver coins x lower upper base mem T)
    (low : lower' ≤ lower) (high : upper ≤ upper') :
    SavedRange family c solver coins x lower' upper' base mem T := by
  induction T generalizing x base with
  | zero => trivial
  | succ T induction =>
      exact ⟨stored.1.weaken family c solver coins low high, induction stored.2⟩

theorem SavedAt.preserve {x : GridOpening (Fin n) c} {lower upper cell : ℕ} {before after : ℕ → ℕ}
    (stored : SavedAt family c solver coins x lower upper cell before)
    (pointer : after cell = before cell)
    (frame : ∀ address, lower ≤ address → address < upper → after address = before address) :
    SavedAt family c solver coins x lower upper cell after := by
  obtain ⟨tableLower, tableUpper, snapshot⟩ := stored
  refine ⟨by simpa only [pointer] using tableLower, by simpa only [pointer] using tableUpper, ?_⟩
  rw [pointer]
  exact snapshot.preserve family c solver coins tableLower tableUpper le_rfl frame

/-- Exact state correspondence to the recorded mathematical execution,
which uses the same designated ordered oracle. -/
theorem finalOpening_recorded (requests : 0 < h) (x : GridOpening (Fin n) c)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i))) (T : ℕ) :
    finalOpening family c solver coins x T =
      (family.system.recordedSweeps c (family.oracle c.denominator c.positive solver coins) requests x initial T).finalOpening := by
  induction T generalizing x initial with
  | zero => rfl
  | succ T induction =>
      have completed :
          (family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) x initial h).opening =
            finish family c solver coins x :=
        family.system.recordedPrefix_opening c (family.oracle c.denominator c.positive solver coins) x initial h
      by_cases last : T = 0
      · simp only [finalOpening, ResourceSystem.recordedSweeps, if_pos last, completed]
      · simp only [finalOpening, ResourceSystem.recordedSweeps, if_neg last, completed]
        exact induction (next family c solver coins x) _

/-- Starting at the existing sweep index gives the same next state. -/
theorem next_start (t : ℕ) :
    next family c solver coins
      (family.system.start c (family.oracle c.denominator c.positive solver coins) t) =
      family.system.start c (family.oracle c.denominator c.positive solver coins) (t + 1) := rfl

def allocation (B : ℕ) (entries : List (Entry h)) : ℕ := allocations family c solver B entries + h + 3 * n

def instructionUnit (B : ℕ) (entries : List (Entry h)) : ℕ :=
  instructionBound family c solver B entries + 17 * h + 500 * n + 600

end BuyAtBulkTight.Solver.ExecutableSequentialSweeps

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSweeps.finalOpening_recorded
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSweeps.SavedAt.preserve
