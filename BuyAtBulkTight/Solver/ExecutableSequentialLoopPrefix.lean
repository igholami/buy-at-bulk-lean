import BuyAtBulkTight.Solver.ExecutableSequentialLoop
import BuyAtBulkTight.Solver.ExecutableSequentialPrefix

set_option autoImplicit false

/-! Ordered physical request records refine the completed sequential
prefix. The final raw arrays encode the loads of its same stored flows. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialLoop

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse
open ExecutableSequential ExecutableSplitNumbering

local instance loopPrefixDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance loopPrefixDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance loopPrefixPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def schedule (darts rentals flowCells : Fin h → ℕ) : List (Entry h) :=
  List.ofFn (fun i => ⟨i, darts i, rentals i, flowCells i⟩)

theorem finalState_append (x : GridOpening (Fin n) c) (left right : List (Entry h)) :
    finalState family c solver coins x (left ++ right) =
      finalState family c solver coins (finalState family c solver coins x left) right := by
  induction left generalizing x with
  | nil => rfl
  | cons entry entries induction =>
      exact induction (nextState family c solver coins entry x)

theorem finalState_take_schedule (darts rentals flowCells : Fin h → ℕ)
    (x : GridOpening (Fin n) c) (k : ℕ) (within : k ≤ h) :
    finalState family c solver coins x ((schedule darts rentals flowCells).take k) =
      family.system.sweepPrefix c (family.oracle c.denominator c.positive solver coins) x k := by
  induction k with
  | zero => rfl
  | succ k induction =>
      have less : k < h := by omega
      rw [List.take_succ_eq_append_getElem (by simpa only [schedule, List.length_ofFn] using less)]
      rw [finalState_append, induction (by omega)]
      simp only [finalState, ResourceSystem.sweepPrefix, dif_pos less, nextState, schedule, List.getElem_ofFn]

theorem finalState_schedule (darts rentals flowCells : Fin h → ℕ) (x : GridOpening (Fin n) c) :
    finalState family c solver coins x (schedule darts rentals flowCells) =
      family.system.finish c (family.oracle c.denominator c.positive solver coins) x := by
  have exactPrefix := finalState_take_schedule family c solver coins darts rentals flowCells x h le_rfl
  rw [List.take_of_length_le (by simp only [schedule, List.length_ofFn]; exact le_rfl)] at exactPrefix
  exact exactPrefix

theorem FlowsAt.get {entries : List (Entry h)} {x : GridOpening (Fin n) c}
    {lower upper : ℕ} {mem : ℕ → ℕ} (stored : FlowsAt family c solver coins x lower upper mem entries)
    (k : ℕ) (within : k < entries.length) :
    FlowAt family c solver coins entries[k]
      (finalState family c solver coins x (entries.take k)) lower upper mem := by
  induction entries generalizing x k with
  | nil => simp at within
  | cons entry entries induction =>
      cases k with
      | zero => exact stored.1
      | succ k =>
          exact induction stored.2 k (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within)

theorem stored_sweep_flow (darts rentals flowCells : Fin h → ℕ) (x : GridOpening (Fin n) c)
    {lower upper : ℕ} {mem : ℕ → ℕ}
    (stored : FlowsAt family c solver coins x lower upper mem (schedule darts rentals flowCells)) (i : Fin h) :
    FlowAt family c solver coins ⟨i, darts i, rentals i, flowCells i⟩
      (family.system.sweepPrefix c (family.oracle c.denominator c.positive solver coins) x i.val)
      lower upper mem := by
  have read := stored.get family c solver coins i.val (by simpa only [schedule, List.length_ofFn] using i.isLt)
  rw [finalState_take_schedule family c solver coins darts rentals flowCells x i.val i.isLt.le] at read
  simpa only [schedule, List.getElem_ofFn] using read

/-- A completed recorded prefix stores exactly the path witness decoded
from the raw first array used at that request, at the same opening state. -/
theorem completed_flow (x : GridOpening (Fin n) c)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i))) (i : Fin h) :
    (family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) x initial h).flows i =
      pathFlow (family.dartOrder i)
        (family.gridRequest c i
          (family.system.sweepPrefix c (family.oracle c.denominator c.positive solver coins) x i.val)) solver coins := by
  rw [ResourceSystem.recordedPrefix_flow _ _ _ _ _ _ _ i.isLt]
  rfl

/-- The actual two resource-segment cells encode the load of the same
recorded prefix flow. This permits integer candidate-cost scans without
executing the path decomposition. -/
theorem stored_sweep_load (darts rentals flowCells : Fin h → ℕ) (x : GridOpening (Fin n) c)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)))
    {lower upper : ℕ} {mem : ℕ → ℕ}
    (stored : FlowsAt family c solver coins x lower upper mem (schedule darts rentals flowCells))
    (i : Fin h) (v : Fin n) :
    (mem (mem (flowCells i) + 2 * v.val) + mem (mem (flowCells i) + (2 * v.val + 1)) : ℝ) =
      (c.denominator : ℝ) * family.system.load i
        ((family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) x initial h).flows i) v := by
  let input := family.gridRequest c i
    (family.system.sweepPrefix c (family.oracle c.denominator c.positive solver coins) x i.val)
  have read := (stored_sweep_flow family c solver coins darts rentals flowCells x stored i).2.2
  have firstRead := read (.inl (v, false))
  have secondRead := read (.inl (v, true))
  simp only [arcNumber_resource, Fin.val_castAdd, vertexNumber_false, vertexNumber_true] at firstRead secondRead
  have firstReal : (mem (mem (flowCells i) + 2 * v.val) : ℝ) =
      ((decodedFirst (family.dartOrder i) input solver coins).flow (.inl (v, false)) : ℝ) := by
    exact_mod_cast firstRead
  have secondReal : (mem (mem (flowCells i) + (2 * v.val + 1)) : ℝ) =
      ((decodedFirst (family.dartOrder i) input solver coins).flow (.inl (v, true)) : ℝ) := by
    exact_mod_cast secondRead
  rw [firstReal, secondReal, completed_flow family c solver coins x initial i]
  dsimp only [Family.system]
  erw [graphResourceSystem_load]
  exact ((projection_exact (family.dartOrder i) input solver coins).1 v).symm

end BuyAtBulkTight.Solver.ExecutableSequentialLoop

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialLoop.finalState_schedule
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialLoop.stored_sweep_load
