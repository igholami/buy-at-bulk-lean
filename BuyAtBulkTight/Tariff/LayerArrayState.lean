import BuyAtBulkTight.Tariff.LayerRowPrepare

/-! Physical layout and loop invariant for the full copy-proportion matrix.
Each row contains the dummy entry followed by all ordinary layer entries. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerArray
open OAI.Optimization.LinearProgramming RAM RAM.Block

def copyOffset {h : ℕ} : Option (Fin h) → ℕ
  | none => 0
  | some j => j.val+1

theorem copyOffset_le {h : ℕ} (j : Option (Fin h)) : copyOffset j ≤ h := by
  cases j with
  | none => exact Nat.zero_le _
  | some j => exact j.isLt

theorem row_entry_lt_next {h : ℕ} (r : ℕ) (j : Option (Fin h)) :
    r*(h+1)+copyOffset j < (r+1)*(h+1) := by
  have := copyOffset_le j
  rw [Nat.add_mul]
  omega

theorem row_entry_lt_current {h : ℕ} {r done : ℕ} (less : r < done) (j : Option (Fin h)) :
    r*(h+1)+copyOffset j < done*(h+1) :=
  (row_entry_lt_next r j).trans_le (Nat.mul_le_mul_right _ less)

structure Table {h : ℕ} (z : Fin h → ℚ) (B source sorted out : ℕ)
    (initial : Memory ℚ) : Prop where
  source_low : 6 ≤ source
  source_end : source+h ≤ sorted
  sorted_end : sorted+h < out
  source_pointer : initial.index 6 = source
  output_pointer : initial.index 9 = out
  size : initial.index 11 = h
  sorted_header : initial.index 13 = sorted
  original : ∀ i : Fin h, initial.data (source+i.val) = z i
  sorted_values : ∀ k, k ≤ h → initial.data (sorted+k) = rationalAt z k
  original_bits : ∀ i : Fin h, ratBits (initial.data (source+i.val)) ≤ B
  sorted_bits : ∀ k, k ≤ h → ratBits (initial.data (sorted+k)) ≤ B
  safe : Bounded (9+12*B) initial

theorem Table.sorted_low {h : ℕ} {z : Fin h → ℚ} {B source sorted out : ℕ}
    {initial : Memory ℚ} (table : Table z B source sorted out initial) : 6 ≤ sorted := by
  have := table.source_low
  have := table.source_end
  omega

theorem Table.output_low {h : ℕ} {z : Fin h → ℚ} {B source sorted out : ℕ}
    {initial : Memory ℚ} (table : Table z B source sorted out initial) : 6 ≤ out := by
  have := table.sorted_low
  have := table.sorted_end
  omega

structure Invariant {h : ℕ} (z : Fin h → ℚ) (B source sorted out : ℕ)
    (initial : Memory ℚ) (remaining : ℕ) (s : Memory ℚ) : Prop where
  safe : Bounded (9+12*B) s
  remaining_le : remaining ≤ h
  source_pointer : s.index 6 = source+(h-remaining)
  output_pointer : s.index 9 = out+(h-remaining)*(h+1)
  counter : s.index 15 = h-remaining
  size : s.index 11 = h
  sorted_header : s.index 13 = sorted
  index_frame : ∀ j, 16 ≤ j → s.index j = initial.index j
  data_frame : ∀ j, 6 ≤ j → (j < out ∨ out+h*(h+1) ≤ j) → s.data j = initial.data j
  output : ∀ i : Fin h, i.val < h-remaining → ∀ j : Option (Fin h),
    s.data (out+i.val*(h+1)+copyOffset j) = RationalCopies.proportion z i j

theorem Invariant.original_read {h : ℕ} {z : Fin h → ℚ} {B source sorted out n : ℕ}
    {initial s : Memory ℚ} (table : Table z B source sorted out initial)
    (inv : Invariant z B source sorted out initial n s) (i : Fin h) :
    s.data (source+i.val) = initial.data (source+i.val) :=
  inv.data_frame _ (by have := table.source_low; omega) (Or.inl (by
    have := table.source_end
    have := table.sorted_end
    have := i.isLt
    omega))

theorem Invariant.sorted_read {h : ℕ} {z : Fin h → ℚ} {B source sorted out n : ℕ}
    {initial s : Memory ℚ} (table : Table z B source sorted out initial)
    (inv : Invariant z B source sorted out initial n s) (k : ℕ) (within : k ≤ h) :
    s.data (sorted+k) = initial.data (sorted+k) :=
  inv.data_frame _ (by have := table.sorted_low; omega) (Or.inl (by have := table.sorted_end; omega))

theorem Invariant.prepared_original {h : ℕ} {z : Fin h → ℚ} {B source sorted out n : ℕ}
    {initial s : Memory ℚ} (table : Table z B source sorted out initial)
    (inv : Invariant z B source sorted out initial n s) (i : Fin h) :
    (prepared s).data (source+i.val) = initial.data (source+i.val) := by
  rw [prepared_frame s _ (by have := table.source_low; omega) (by
    rw [inv.output_pointer]
    have := table.source_end
    have := table.sorted_end
    have := i.isLt
    omega)]
  exact inv.original_read table i

theorem Invariant.prepared_sorted {h : ℕ} {z : Fin h → ℚ} {B source sorted out n : ℕ}
    {initial s : Memory ℚ} (table : Table z B source sorted out initial)
    (inv : Invariant z B source sorted out initial n s) (k : ℕ) (within : k ≤ h) :
    (prepared s).data (sorted+k) = initial.data (sorted+k) := by
  rw [prepared_frame s _ (by have := table.sorted_low; omega) (by
    rw [inv.output_pointer]
    have := table.sorted_end
    omega)]
  exact inv.sorted_read table k within

theorem Invariant.rowTable {h : ℕ} {z : Fin h → ℚ} {B source sorted out n : ℕ}
    {initial s : Memory ℚ} (table : Table z B source sorted out initial)
    (inv : Invariant z B source sorted out initial (n+1) s)
    (less : h-(n+1) < h) (safe : Bounded (9+12*B) (prepared s)) :
    LayerRow.Table z ⟨h-(n+1), less⟩ B (source+(h-(n+1))) sorted
      (s.index 9+1) (prepared s) := by
  refine ⟨by have := table.source_low; omega, table.sorted_low, ?_, ?_,
    (prepared_index_frame s 6 (by decide)).trans inv.source_pointer,
    (prepared_seven s).trans inv.sorted_header,
    by rw [prepared_eight, inv.sorted_header], prepared_nine s, prepared_ten s,
    (prepared_index_frame s 11 (by decide)).trans inv.size, ?_, ?_, ?_, ?_, safe⟩
  · rw [inv.output_pointer]
    have := table.source_end
    have := table.sorted_end
    omega
  · rw [inv.output_pointer]
    have := table.sorted_end
    omega
  · exact (inv.prepared_original table ⟨_,less⟩).trans (table.original ⟨_,less⟩)
  · intro k within
    exact (inv.prepared_sorted table k within).trans (table.sorted_values k within)
  · rw [inv.prepared_original table ⟨_,less⟩]
    exact table.original_bits ⟨_,less⟩
  · intro k within
    rw [inv.prepared_sorted table k within]
    exact table.sorted_bits k within

end BuyAtBulkTight.Tariff.RationalMachine.LayerArray
