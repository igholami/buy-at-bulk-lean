import BuyAtBulkTight.Tariff.RationalSortState
import BuyAtBulkTight.Tariff.RationalSelectionMark

/-! Physical input, flag and output arrays for the repeated-maximum sort. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM

structure SortTable {h : ℕ} (z : Fin h → ℚ) (B source flags out : ℕ) (initial : Memory ℚ) : Prop where
  source_low : 2 ≤ source
  flags_low : 32 ≤ flags
  input_before_output : source+h ≤ out
  size : initial.index 10 = h
  one : initial.index 14 = 1
  source_header : initial.index 11 = source
  flags_header : initial.index 12 = flags
  output_header : initial.index 13 = out
  values : ∀ i : Fin h, initial.data (source+i.val) = z i
  initial_flags : ∀ i : Fin h, initial.index (flags+i.val) = 0
  safe : Bounded B initial
  zero_bits : 3 ≤ B

structure SortMemoryInvariant {h : ℕ} {z : Fin h → ℚ} (B flagBase out : ℕ)
    (initial : Memory ℚ) (state : SortState z) (s : Memory ℚ) : Prop where
  safe : Bounded B s
  parameters : ∀ j, 10 ≤ j → j ≤ 14 → s.index j = initial.index j
  counter : s.index 9 = state.output.length
  pointer : s.index 8 = out+state.output.length
  flags : ∀ i : Fin h, s.index (flagBase+i.val) = if state.used i then 1 else 0
  data_frame : ∀ j, 2 ≤ j → (j < out ∨ out+h ≤ j) → s.data j = initial.data j
  output : ∀ j (within : j < state.output.length), s.data (out+j) = state.output[j]
  low_indices : ∀ j, j < 3 → s.index j = initial.index j
  high_indices : ∀ j, 17 ≤ j → (j < flagBase ∨ flagBase+h ≤ j) → s.index j = initial.index j

theorem SortTable.output_low {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial : Memory ℚ} (table : SortTable z B source flags out initial) : 2 ≤ out := by
  have first := table.source_low
  have separation := table.input_before_output
  omega

theorem SortMemoryInvariant.scanTable {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial s : Memory ℚ} {state : SortState z}
    (table : SortTable z B source flags out initial)
    (inv : SortMemoryInvariant B flags out initial state s) :
    ScanTable z state.used B source flags s := by
  refine ⟨table.source_low, by have := table.flags_low; omega,
    (inv.parameters 10 (by decide) (by decide)).trans table.size,
    (inv.parameters 14 (by decide) (by decide)).trans table.one,
    (inv.parameters 11 (by decide) (by decide)).trans table.source_header,
    (inv.parameters 12 (by decide) (by decide)).trans table.flags_header,
    ?_, inv.flags, inv.safe, table.zero_bits⟩
  intro i
  rw [inv.data_frame _ (by have := table.source_low; omega) (Or.inl (by
    have less := i.isLt
    have separation := table.input_before_output
    omega))]
  exact table.values i

theorem SortMemoryInvariant.after_scan {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial s final : Memory ℚ} {state : SortState z}
    (table : SortTable z B source flags out initial)
    (inv : SortMemoryInvariant B flags out initial state s)
    (scan : ScanInvariant z state.used B source flags s 0 final) :
    SortMemoryInvariant B flags out initial state final := by
  refine ⟨scan.safe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j low high
    exact (scan.index_frame j (by right; omega)).trans (inv.parameters j low high)
  · exact (scan.index_frame 9 (by decide)).trans inv.counter
  · exact (scan.index_frame 8 (by decide)).trans inv.pointer
  · intro i
    exact (scan.index_frame (flags+i.val) (by
      right
      have low := table.flags_low
      omega)).trans (inv.flags i)
  · intro j low outside
    exact (scan.data_frame j low).trans (inv.data_frame j low outside)
  · intro j within
    exact (scan.data_frame (out+j) (by have := table.output_low; omega)).trans (inv.output j within)

  · intro j low
    exact (scan.index_frame j (Or.inl low)).trans (inv.low_indices j low)

  · intro j high outside
    exact (scan.index_frame j (by right; omega)).trans (inv.high_indices j high outside)

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan
