import BuyAtBulkTight.Solver.ExecutableSequentialLoopPrefix

set_option autoImplicit false

/-! A saved sweep is a contiguous table of pointers to its actual raw
first-flow arrays. It remains independent of the mutable working table. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialLoop

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse ExecutableSequential

local instance snapshotDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance snapshotDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance snapshotPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def Snapshot (x : GridOpening (Fin n) c) (lower upper table : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin h, lower ≤ mem (table + i.val) ∧
    mem (table + i.val) + (2 * n + family.dartCount i) ≤ upper ∧
    ∀ a : SplitArc (family.graphs i),
      (mem (mem (table + i.val) + (ExecutableSplitNumbering.arcNumber (family.graphs i) (family.dartOrder i) a).val) : ℤ) =
        (decodedFirst (family.dartOrder i)
          (family.gridRequest c i
            (family.system.sweepPrefix c (family.oracle c.denominator c.positive solver coins) x i.val)) solver coins).flow a

theorem snapshot_of_copy (darts rentals : Fin h → ℕ) (x : GridOpening (Fin n) c)
    {lower upper oldTable newTable : ℕ} {before after : ℕ → ℕ}
    (stored : FlowsAt family c solver coins x lower upper before
      (schedule darts rentals (fun i => oldTable + i.val)))
    (copied : ∀ i < h, after (newTable + i) = before (oldTable + i))
    (frame : ∀ address, lower ≤ address → address < upper → after address = before address) :
    Snapshot family c solver coins x lower upper newTable after := by
  intro i
  obtain ⟨arrayLower, arrayUpper, read⟩ :=
    stored_sweep_flow family c solver coins darts rentals (fun i => oldTable + i.val) x stored i
  have table := copied i.val i.isLt
  refine ⟨by simpa only [table] using arrayLower, by simpa only [table] using arrayUpper, ?_⟩
  intro a
  have index := (ExecutableSplitNumbering.arcNumber (family.graphs i) (family.dartOrder i) a).isLt
  change lower ≤ before (oldTable + i.val) at arrayLower
  change before (oldTable + i.val) + (2 * n + family.dartCount i) ≤ upper at arrayUpper
  rw [table, frame _ (by omega) (by omega)]
  exact read a

theorem Snapshot.preserve {x : GridOpening (Fin n) c} {lower upper table endHeap : ℕ}
    {before after : ℕ → ℕ} (stored : Snapshot family c solver coins x lower upper table before)
    (tableLower : lower ≤ table) (tableUpper : table + h ≤ endHeap) (arrayUpper : upper ≤ endHeap)
    (frame : ∀ address, lower ≤ address → address < endHeap → after address = before address) :
    Snapshot family c solver coins x lower upper table after := by
  intro i
  obtain ⟨arrayLower, bound, read⟩ := stored i
  have table := frame (table + i.val) (by omega) (by have within := i.isLt; omega)
  refine ⟨by simpa only [table] using arrayLower, by simpa only [table] using bound, ?_⟩
  intro a
  have index := (ExecutableSplitNumbering.arcNumber (family.graphs i) (family.dartOrder i) a).isLt
  rw [table, frame _ (by omega) (by omega)]
  exact read a

/-- Saved pointer tables retain the exact completed-prefix load, for
integer cost evaluation and candidate selection on actual arrays. -/
theorem Snapshot.load {x : GridOpening (Fin n) c} {lower upper table : ℕ} {mem : ℕ → ℕ}
    (stored : Snapshot family c solver coins x lower upper table mem)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)))
    (i : Fin h) (v : Fin n) :
    (mem (mem (table + i.val) + 2 * v.val) + mem (mem (table + i.val) + (2 * v.val + 1)) : ℝ) =
      (c.denominator : ℝ) * family.system.load i
        ((family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) x initial h).flows i) v := by
  let input := family.gridRequest c i
    (family.system.sweepPrefix c (family.oracle c.denominator c.positive solver coins) x i.val)
  have firstRead := (stored i).2.2 (.inl (v, false))
  have secondRead := (stored i).2.2 (.inl (v, true))
  simp only [ExecutableSplitNumbering.arcNumber_resource, Fin.val_castAdd,
    ExecutableSplitNumbering.vertexNumber_false, ExecutableSplitNumbering.vertexNumber_true] at firstRead secondRead
  have firstReal : (mem (mem (table + i.val) + 2 * v.val) : ℝ) =
      ((decodedFirst (family.dartOrder i) input solver coins).flow (.inl (v, false)) : ℝ) := by exact_mod_cast firstRead
  have secondReal : (mem (mem (table + i.val) + (2 * v.val + 1)) : ℝ) =
      ((decodedFirst (family.dartOrder i) input solver coins).flow (.inl (v, true)) : ℝ) := by exact_mod_cast secondRead
  rw [firstReal, secondReal, completed_flow family c solver coins x initial i]
  dsimp only [Family.system]
  erw [graphResourceSystem_load]
  exact ((projection_exact (family.dartOrder i) input solver coins).1 v).symm

end BuyAtBulkTight.Solver.ExecutableSequentialLoop

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialLoop.snapshot_of_copy
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialLoop.Snapshot.load
