import BuyAtBulkTight.Tariff.GraphLayerHeaders

/-! Input and retained-prefix invariants for the complete graph-wide layer
computation. Every vertex receives its own sorted segment and copy matrix. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphLayers
open OAI.Optimization.LinearProgramming RAM RAM.Block

theorem sortedBase_succ (V h v : ℕ) : sortedBase V h (v+1) = sortedBase V h v+(h+1)^2 := by
  unfold sortedBase
  ring

theorem sortedBase_mono (V h : ℕ) {a b : ℕ} (le : a ≤ b) : sortedBase V h a ≤ sortedBase V h b := by
  unfold sortedBase
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem flagBase_succ (h v : ℕ) : flagBase h (v+1) = flagBase h v+h := by
  unfold flagBase
  ring

theorem source_before {V h : ℕ} (v : Fin V) (i : Fin h) : sourceBase h v+i.val < sortedBase V h 0 := by
  have block := Nat.mul_le_mul_right h v.isLt
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at block
  dsimp [sourceBase, sortedBase]
  have := i.isLt
  omega

theorem source_end {V h : ℕ} (v : Fin V) : sourceBase h v+h ≤ sortedBase V h v := by
  have block := Nat.mul_le_mul_right h v.isLt
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at block
  dsimp [sourceBase, sortedBase]
  omega

theorem sorted_entry_lt_next (V h v k : ℕ) (within : k ≤ h) :
    sortedBase V h v+k < sortedBase V h (v+1) := by
  rw [sortedBase_succ]
  nlinarith [Nat.zero_le (h*h)]

theorem copy_entry_lt_next {V h : ℕ} (v : ℕ) (i : Fin h) (j : Option (Fin h)) :
    copyBase V h v+i.val*(h+1)+LayerArray.copyOffset j < sortedBase V h (v+1) := by
  have inner := LayerArray.row_entry_lt_current i.isLt j
  rw [sortedBase_succ]
  dsimp [copyBase, LayerSegment.proportionBase]
  nlinarith

structure Encoding {V h : ℕ} (z : Fin V → Fin h → ℚ) (B : ℕ) (initial : Memory ℚ) : Prop where
  vertices : initial.index 1 = V
  commodities : initial.index 2 = h
  originals : ∀ (v : Fin V) (i : Fin h), initial.data (sourceBase h v+i.val) = z v i
  flags : ∀ (v : Fin V) (i : Fin h), initial.index (flagBase h v+i.val) = 0
  sentinels : ∀ v : Fin V, initial.data (sortedBase V h v+h) = 0
  value_bits : ∀ v i, ratBits (z v i) ≤ B
  zero_bits : 3 ≤ B
  safe : Bounded (9+12*B) initial

structure Invariant {V h : ℕ} (z : Fin V → Fin h → ℚ) (B : ℕ)
    (initial : Memory ℚ) (remaining : ℕ) (s : Memory ℚ) : Prop where
  safe : Bounded (9+12*B) s
  remaining_le : remaining ≤ V
  current : s.index 0 = V-remaining
  vertices : s.index 1 = V
  commodities : s.index 2 = h
  data_frame : ∀ j, 6 ≤ j → (j < sortedBase V h 0 ∨ sortedBase V h (V-remaining) ≤ j) →
    s.data j = initial.data j
  flag_frame : ∀ j, flagBase h (V-remaining) ≤ j → s.index j = initial.index j
  proportions : ∀ (v : Fin V), v.val < V-remaining → ∀ (i : Fin h) (j : Option (Fin h)),
    s.data (copyBase V h v+i.val*(h+1)+LayerArray.copyOffset j) = RationalCopies.proportion (z v) i j
  endpoints : ∀ (v : Fin V), v.val < V-remaining → ∀ k, k ≤ h →
    s.data (sortedBase V h v+k) = rationalAt (z v) k

theorem Invariant.originals {V h : ℕ} {z : Fin V → Fin h → ℚ} {B remaining : ℕ}
    {initial s : Memory ℚ} (encoding : Encoding z B initial) (inv : Invariant z B initial remaining s)
    (v : Fin V) (i : Fin h) : s.data (sourceBase h v+i.val) = z v i := by
  rw [inv.data_frame _ (by dsimp [sourceBase]; omega) (Or.inl (source_before v i))]
  exact encoding.originals v i

end BuyAtBulkTight.Tariff.RationalMachine.GraphLayers
