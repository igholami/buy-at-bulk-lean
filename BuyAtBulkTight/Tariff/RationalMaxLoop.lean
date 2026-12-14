import BuyAtBulkTight.Tariff.RationalMaxPrefix

/-! The complete bounded rational maximum scan. Each input flag and scalar
is read from its actual array, and the returned maximum is exactly the
filtered-prefix argmax used by the executable selection sort. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

variable {h : ℕ}

structure ScanTable (z : Fin h → ℚ) (used : Fin h → Bool)
    (B source flags : ℕ) (m : Memory ℚ) : Prop where
  source_low : 2 ≤ source
  flags_low : 17 ≤ flags
  size : m.index 10 = h
  one : m.index 14 = 1
  source_header : m.index 11 = source
  flags_header : m.index 12 = flags
  values : ∀ i : Fin h, m.data (source+i.val) = z i
  flags : ∀ i : Fin h, m.index (flags+i.val) = if used i then 1 else 0
  safe : Bounded B m
  zero_bits : 3 ≤ B

structure ScanInvariant (z : Fin h → ℚ) (used : Fin h → Bool)
    (B source flags : ℕ) (initial : Memory ℚ) (remaining : ℕ) (s : Memory ℚ) : Prop where
  safe : Bounded B s
  remaining_le : remaining ≤ h
  source_pointer : s.index 4 = source+(h-remaining)
  flag_pointer : s.index 5 = flags+(h-remaining)
  counter : s.index 7 = h-remaining
  code : s.index 6 = bestCode (selected z used (h-remaining))
  value : s.data 0 = bestValue z (selected z used (h-remaining))
  index_frame : ∀ j, j < 3 ∨ (7 < j ∧ j ≠ 16) → s.index j = initial.index j
  data_frame : ∀ j, 2 ≤ j → s.data j = initial.data j

theorem ScanInvariant.next {z : Fin h → ℚ} {used : Fin h → Bool}
    {B source flags n : ℕ} {initial s : Memory ℚ}
    (table : ScanTable z used B source flags initial)
    (inv : ScanInvariant z used B source flags initial (n+1) s) :
    ∃ cost, cost ≤ 14 ∧ Eval (Bounded B) step s cost (stepResult s) ∧
      ScanInvariant z used B source flags initial n (stepResult s) := by
  have less : h-(n+1) < h := by have := inv.remaining_le; omega
  let j : Fin h := ⟨h-(n+1), less⟩
  have size : s.index 10 = h := (inv.index_frame 10 (by decide)).trans table.size
  have one : s.index 14 = 1 := (inv.index_frame 14 (by decide)).trans table.one
  have sourceValue : s.data (s.index 4) = z j := by
    rw [inv.source_pointer, inv.data_frame _ (by have := table.source_low; omega)]
    exact table.values j
  have sourceFlag : s.index (s.index 5) = if used j then 1 else 0 := by
    rw [inv.flag_pointer, inv.index_frame _ (by
      right
      have low := table.flags_low
      exact ⟨by omega, by omega⟩)]
    exact table.flags j
  have best := stepResult_best z (selected z used (h-(n+1))) j s size inv.code
    inv.value inv.counter sourceValue
  have nextSelected :
      (if s.index (s.index 5) = 0 then choose z (selected z used (h-(n+1))) j
       else selected z used (h-(n+1))) = selected z used (h-n) := by
    have following : h-n = j.val+1 := by have := inv.remaining_le; dsimp [j]; omega
    rw [sourceFlag, following, selected_succ]
    cases used j <;> rfl
  dsimp only at best
  rw [nextSelected] at best
  obtain ⟨cost, bound, run⟩ := step_correct s B inv.safe one
  obtain ⟨sourceStep, flagStep, counterStep⟩ := stepResult_pointers s
  refine ⟨cost, bound, run, run.safe_end, by have := inv.remaining_le; omega,
    ?_, ?_, ?_, best.1, best.2, ?_, ?_⟩
  · rw [sourceStep, inv.source_pointer]
    have := inv.remaining_le
    omega
  · rw [flagStep, inv.flag_pointer]
    have := inv.remaining_le
    omega
  · rw [counterStep, inv.counter]
    have := inv.remaining_le
    omega
  · intro k outside
    exact (stepResult_index_frame s k outside).trans (inv.index_frame k outside)
  · intro k low
    exact (stepResult_data_frame s k low).trans (inv.data_frame k low)

def scanLoop : Block := .loop (.addrLT 7 10) step

theorem scanLoop_correct {z : Fin h → ℚ} {used : Fin h → Bool}
    {B source flags : ℕ} {initial start : Memory ℚ}
    (table : ScanTable z used B source flags initial)
    (inv : ScanInvariant z used B source flags initial h start) :
    ∃ cost final, Eval (Bounded B) scanLoop start cost final ∧ cost ≤ 16*h+1 ∧
      ScanInvariant z used B source flags initial 0 final := by
  let I := ScanInvariant z used B source flags initial
  have stop (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 7 10).test s = false := by
    have size := (inv.index_frame 10 (by decide)).trans table.size
    simp only [Cond.test, inv.counter, Nat.sub_zero, size, lt_self_iff_false, decide_false]
  have positive (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      (Cond.addrLT 7 10).test s = true := by
    have size := (inv.index_frame 10 (by decide)).trans table.size
    have less : h-(n+1) < h := by have := inv.remaining_le; omega
    simp only [Cond.test, inv.counter, size, less, decide_true]
  have body (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      ∃ cost final, Eval (Bounded B) step s cost final ∧ cost ≤ 14 ∧ I n final := by
    obtain ⟨cost, count, run, next⟩ := inv.next table
    exact ⟨cost, stepResult s, run, count, next⟩
  obtain ⟨cost, final, run, count, finish⟩ := Tape.loop_down (.addrLT 7 10) step I 14
    (fun _ inv => inv.safe) stop positive body h start inv
  exact ⟨cost, final, run, by omega, finish⟩

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.scanLoop_correct
