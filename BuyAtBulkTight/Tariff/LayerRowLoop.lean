import BuyAtBulkTight.Tariff.LayerRowStep

/-! One complete row of ordinary copy proportions. The loop consumes the
actual sorted endpoint array, including its zero sentinel. Its frame covers
all other rows, the original inputs, and all retained sorted values. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerRow
open OAI.Optimization.LinearProgramming RAM RAM.Block

noncomputable def entry {h : ℕ} (z : Fin h → ℚ) (i : Fin h) (k : ℕ) : ℚ :=
  if less : k < h then RationalCopies.proportion z i (some ⟨k,less⟩) else 0

theorem entry_fin {h : ℕ} (z : Fin h → ℚ) (i j : Fin h) :
    entry z i j.val = RationalCopies.proportion z i (some j) := by
  simp only [entry, j.isLt, ↓reduceDIte]

structure Table {h : ℕ} (z : Fin h → ℚ) (i : Fin h)
    (B source sorted out : ℕ) (initial : Memory ℚ) : Prop where
  source_low : 6 ≤ source
  sorted_low : 6 ≤ sorted
  source_before : source < out
  sorted_before : sorted+h < out
  source_pointer : initial.index 6 = source
  top_pointer : initial.index 7 = sorted
  bottom_pointer : initial.index 8 = sorted+1
  output_pointer : initial.index 9 = out
  counter : initial.index 10 = 0
  size : initial.index 11 = h
  original : initial.data source = z i
  sorted_values : ∀ k, k ≤ h → initial.data (sorted+k) = rationalAt z k
  original_bits : ratBits (initial.data source) ≤ B
  sorted_bits : ∀ k, k ≤ h → ratBits (initial.data (sorted+k)) ≤ B
  safe : Bounded (9+12*B) initial

structure Invariant {h : ℕ} (z : Fin h → ℚ) (i : Fin h)
    (B source sorted out : ℕ) (initial : Memory ℚ) (remaining : ℕ) (s : Memory ℚ) : Prop where
  safe : Bounded (9+12*B) s
  remaining_le : remaining ≤ h
  source_pointer : s.index 6 = source
  top_pointer : s.index 7 = sorted+(h-remaining)
  bottom_pointer : s.index 8 = sorted+(h-remaining)+1
  output_pointer : s.index 9 = out+(h-remaining)
  counter : s.index 10 = h-remaining
  index_frame : ∀ j, 11 ≤ j → s.index j = initial.index j
  data_frame : ∀ j, 6 ≤ j → (j < out ∨ out+h ≤ j) → s.data j = initial.data j
  output : ∀ k, k < h-remaining → s.data (out+k) = entry z i k

theorem Table.initial {h : ℕ} {z : Fin h → ℚ} {i : Fin h}
    {B source sorted out : ℕ} {initial : Memory ℚ}
    (table : Table z i B source sorted out initial) :
    Invariant z i B source sorted out initial h initial := by
  refine ⟨table.safe, le_rfl, table.source_pointer, ?_, ?_, ?_, ?_,
    fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  · simpa only [Nat.sub_self, Nat.add_zero] using table.top_pointer
  · simpa only [Nat.sub_self, Nat.add_zero] using table.bottom_pointer
  · simpa only [Nat.sub_self, Nat.add_zero] using table.output_pointer
  · simpa only [Nat.sub_self] using table.counter
  · simp

theorem Invariant.next {h : ℕ} {z : Fin h → ℚ} {i : Fin h}
    {B source sorted out n : ℕ} {initial s : Memory ℚ}
    (table : Table z i B source sorted out initial)
    (inv : Invariant z i B source sorted out initial (n+1) s) :
    ∃ cost, cost ≤ 16 ∧ Eval (Bounded (9+12*B)) step s cost (stepped s) ∧
      Invariant z i B source sorted out initial n (stepped s) := by
  have done_lt : h-(n+1) < h := by have := inv.remaining_le; omega
  have source_read : s.data (s.index 6) = initial.data source := by
    rw [inv.source_pointer]
    exact inv.data_frame _ table.source_low (Or.inl table.source_before)
  have sorted_read (k : ℕ) (within : k ≤ h) : s.data (sorted+k) = initial.data (sorted+k) :=
    inv.data_frame _ (by have := table.sorted_low; omega) (Or.inl (by have := table.sorted_before; omega))
  have addresses (a : ℕ) (small : a < 3) : 6 ≤ s.index (6+a) := by
    have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · simpa only [Nat.add_zero, inv.source_pointer] using table.source_low
    · change 6 ≤ s.index 7
      rw [inv.top_pointer]
      have := table.sorted_low
      omega
    · change 6 ≤ s.index 8
      rw [inv.bottom_pointer]
      have := table.sorted_low
      omega
  have bits (a : ℕ) (small : a < 3) : ratBits (s.data (s.index (6+a))) ≤ B := by
    have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · change ratBits (s.data (s.index 6)) ≤ B
      rw [source_read]
      exact table.original_bits
    · change ratBits (s.data (s.index 7)) ≤ B
      rw [inv.top_pointer, sorted_read _ (by omega)]
      exact table.sorted_bits _ (by omega)
    · change ratBits (s.data (s.index 8)) ≤ B
      rw [inv.bottom_pointer, Nat.add_assoc, sorted_read _ (by omega)]
      exact table.sorted_bits _ (by omega)
  obtain ⟨cost, count, run⟩ := step_correct s B inv.safe addresses bits
  refine ⟨cost, count, run, run.safe_end, by have := inv.remaining_le; omega,
    (stepped_index_frame s 6 (by decide)).trans inv.source_pointer, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stepped_index _ _ (by decide), inv.top_pointer]
    have := inv.remaining_le
    omega
  · rw [stepped_index _ _ (by decide), inv.bottom_pointer]
    have := inv.remaining_le
    omega
  · rw [stepped_index _ _ (by decide), inv.output_pointer]
    have := inv.remaining_le
    omega
  · rw [stepped_index _ _ (by decide), inv.counter]
    have := inv.remaining_le
    omega
  · intro j low
    exact (stepped_index_frame s j (Or.inr (by omega))).trans (inv.index_frame j low)
  · intro j low outside
    have different : j ≠ s.index 9 := by rw [inv.output_pointer]; rcases outside with left | right <;> omega
    exact (stepped_frame s j low different).trans (inv.data_frame j low outside)
  · intro k within
    by_cases current : k = h-(n+1)
    · let j : Fin h := ⟨h-(n+1), done_lt⟩
      have result := stepped_value z i j s (source_read.trans table.original)
        (by rw [inv.top_pointer, sorted_read _ (by omega)]; exact table.sorted_values _ (by omega))
        (by rw [inv.bottom_pointer, Nat.add_assoc, sorted_read _ (by omega)];
            exact table.sorted_values _ (by omega))
      rw [inv.output_pointer] at result
      simpa only [current, j, entry, done_lt, ↓reduceDIte] using result
    · have old : k < h-(n+1) := by have := inv.remaining_le; omega
      have different : out+k ≠ s.index 9 := by rw [inv.output_pointer]; omega
      exact (stepped_frame s _ (by have := table.source_low; have := table.source_before; omega)
        different).trans (inv.output k old)

def loop : Block := .loop (.addrLT 10 11) step

theorem loop_correct {h : ℕ} {z : Fin h → ℚ} {i : Fin h}
    {B source sorted out : ℕ} {initial : Memory ℚ}
    (table : Table z i B source sorted out initial) :
    ∃ cost final, Eval (Bounded (9+12*B)) loop initial cost final ∧
      cost ≤ 18*h+1 ∧ Invariant z i B source sorted out initial 0 final := by
  let I := Invariant z i B source sorted out initial
  have zero (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 10 11).test s = false := by
    have size := (inv.index_frame 11 (by decide)).trans table.size
    simp only [Cond.test, inv.counter, size, Nat.sub_zero, lt_self_iff_false, decide_false]
  have positive (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      (Cond.addrLT 10 11).test s = true := by
    have size := (inv.index_frame 11 (by decide)).trans table.size
    have less : s.index 10 < s.index 11 := by
      rw [inv.counter, size]
      have := inv.remaining_le
      omega
    simpa only [Cond.test, decide_eq_true_eq] using less
  have body (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      ∃ cost final, Eval (Bounded (9+12*B)) step s cost final ∧ cost ≤ 16 ∧ I n final := by
    obtain ⟨cost, bound, run, next⟩ := inv.next table
    exact ⟨cost, stepped s, run, bound, next⟩
  obtain ⟨cost, final, run, bound, finish⟩ := Tape.loop_down (.addrLT 10 11) step I 16
    (fun _ inv => inv.safe) zero positive body h initial table.initial
  exact ⟨cost, final, run, by omega, finish⟩

end BuyAtBulkTight.Tariff.RationalMachine.LayerRow

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerRow.loop_correct
