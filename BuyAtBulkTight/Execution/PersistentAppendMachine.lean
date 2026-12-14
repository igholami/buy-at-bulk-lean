import BuyAtBulkTight.Execution.SequenceReporter

/-!
# Constant-cost persistent concatenation in the machine

This connects `appendPair` to two actual calls of the three-store allocator. The
new roots represent the forward concatenation and its reverse. Every old root is
preserved, including roots saved before later changes to a dynamic forest.
The exact cost is 54 WordRAM operations, independent of the represented lengths.
-/

namespace BuyAtBulkTight.Execution.PersistentSequence

open WordRAM
open scoped WordRAM

/-- Arguments: frontier, left forward/backward roots, right forward/backward roots. -/
def allocatePair (allocator : Nat) : Stmt :=
  .call 5 allocator [.reg 0, .const 1, .reg 1, .reg 3] ;;
  .call 6 allocator [.reg 5, .const 1, .reg 4, .reg 2] ;;
  .ret (.reg 6)

@[simp] theorem allocatePair_noRand (allocator : Nat) : (allocatePair allocator).NoRand := by
  simp [allocatePair, Stmt.NoRand]

theorem allocatePair_runs {w : Nat} {program : Program} {allocator : Nat}
    (hallocator : program.procs[allocator]? = some allocate) (ω : Nat → Bool)
    (mem : Nat → Nat) (pos limit : Nat) (left right : Ref)
    (hroom : limit + 6 < 2 ^ w)
    (hlf : left.forward < 2 ^ w) (hlb : left.backward < 2 ^ w)
    (hrf : right.forward < 2 ^ w) (hrb : right.backward < 2 ^ w) :
    ∃ result,
      Runs w program ω (allocatePair allocator)
        (startState [limit, left.forward, left.backward, right.forward, right.backward] mem pos)
        (.returned (limit + 6)) result 54 ∧
      result.mem = appendPair mem limit left right ∧ result.pos = pos := by
  let initial := startState [limit, left.forward, left.backward, right.forward, right.backward] mem pos
  let first : State :=
    {mem := putNode mem limit 1 left.forward right.forward,
      regs := (startState [limit, 1, left.forward, right.forward] mem pos).regs, pos := pos}
  let afterFirst : State := {first with regs := Function.update initial.regs 5 (limit + 3)}
  let second : State :=
    {mem := appendPair mem limit left right,
      regs := (startState [limit + 3, 1, right.backward, left.backward] first.mem pos).regs,
      pos := pos}
  let afterSecond : State := {second with regs := Function.update afterFirst.regs 6 (limit + 6)}
  have runFirst : Runs w program ω allocate
      (startState [limit, 1, left.forward, right.forward] mem pos)
      (.returned (limit + 3)) first 20 :=
    allocate_runs program ω mem pos limit 1 left.forward right.forward (by omega) (by omega) hlf hrf
  have runSecond : Runs w program ω allocate
      (startState [limit + 3, 1, right.backward, left.backward] first.mem pos)
      (.returned (limit + 6)) second 20 := by
    simpa only [Nat.add_assoc, second, first, appendPair] using
      allocate_runs program ω first.mem pos (limit + 3) 1 right.backward left.backward
        (by omega) (by omega) hrb hlb
  have hconst : 1 < 2 ^ w := by omega
  have callFirst : Runs w program ω
      (.call 5 allocator [.reg 0, .const 1, .reg 1, .reg 3]) initial .normal afterFirst 25 := by
    apply runs_call_iff.mpr
    refine ⟨[limit, 1, left.forward, right.forward], allocate, .returned (limit + 3), first, 20,
      ?_, hallocator, runFirst, rfl, rfl, rfl⟩
    simp [evalArgs, Expr.eval, initial, startState, hconst]
  have callSecond : Runs w program ω
      (.call 6 allocator [.reg 5, .const 1, .reg 4, .reg 2]) afterFirst .normal afterSecond 25 := by
    apply runs_call_iff.mpr
    refine ⟨[limit + 3, 1, right.backward, left.backward], allocate,
      .returned (limit + 6), second, 20, ?_, hallocator, runSecond, rfl, rfl, rfl⟩
    simp [evalArgs, Expr.eval, afterFirst, initial, startState, hconst]
  refine ⟨afterSecond, ?_, rfl, rfl⟩
  unfold allocatePair
  apply runs_seq_iff.mpr
  right
  refine ⟨afterFirst, 25, 28, callFirst, ?_, rfl⟩
  apply runs_seq_iff.mpr
  right
  refine ⟨afterSecond, 25, 2, callSecond, ?_, rfl⟩
  exact runs_ret_iff.mpr ⟨limit + 6, by simp [Expr.eval, afterSecond], rfl, rfl, rfl⟩

/-- Closed placement of the reporter, allocator, and persistent paired append. -/
def persistentProgram : Program := ⟨[report 0, allocate, allocatePair 1]⟩

theorem persistentProgram_deterministic : persistentProgram.IsDeterministic := by
  simp [persistentProgram, Program.IsDeterministic]

/-- Executing a paired append adds exactly six cells, preserves every saved root, and
establishes both orientations of the new sequence at constant executed cost. -/
theorem appendPair_runs_preserves {w : Nat} (ω : Nat → Bool)
    (mem : Nat → Nat) (pos limit : Nat) (left right : Ref) {xs ys : List Nat}
    (hl : Represents mem limit left xs) (hr : Represents mem limit right ys)
    (hroom : limit + 6 < 2 ^ w) :
    ∃ result,
      Runs w persistentProgram ω (allocatePair 1)
        (startState [limit, left.forward, left.backward, right.forward, right.backward] mem pos)
        (.returned (limit + 6)) result 54 ∧
      Represents result.mem (limit + 6) ⟨limit, limit + 3⟩ (xs ++ ys) ∧
      (∀ saved labels, Represents mem limit saved labels →
        Represents result.mem (limit + 6) saved labels) ∧
      (∀ k, k < limit ∨ limit + 6 ≤ k → result.mem k = mem k) ∧ result.pos = pos := by
  have hlf := hl.1.root_room
  have hlb := hl.2.root_room
  have hrf := hr.1.root_room
  have hrb := hr.2.root_room
  obtain ⟨result, hrun, hmem, hpos⟩ := allocatePair_runs (w := w)
    (program := persistentProgram) (allocator := 1) (by simp [persistentProgram])
    ω mem pos limit left right hroom (by omega) (by omega) (by omega) (by omega)
  refine ⟨result, hrun, ?_, ?_, ?_, hpos⟩
  · rw [hmem]
    exact represents_appendPair hl hr
  · intro saved labels hs
    rw [hmem]
    exact hs.append_pair
  · intro k hk
    rw [hmem]
    exact appendPair_frame mem limit left right k hk

end BuyAtBulkTight.Execution.PersistentSequence
