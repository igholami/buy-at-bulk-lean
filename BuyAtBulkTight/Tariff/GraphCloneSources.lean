import BuyAtBulkTight.Tariff.GraphCloneHeaders

/-! The materialization phase reads the arrays actually produced by the
layer machine. It writes strictly after those arrays and retains them. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates
open OAI.Optimization.LinearProgramming RAM RAM.Block GraphLayers

def sourceBits (B : ℕ) : ℕ := 9+12*B
def workBits (B : ℕ) : ℕ := 3+10*sourceBits B

def copyAt {h : ℕ} (j : Fin (h+1)) : Option (Fin h) :=
  if zero : j.val = 0 then none else some ⟨j.val-1, by have := j.isLt; omega⟩

theorem copyAt_offset {h : ℕ} (j : Fin (h+1)) : LayerArray.copyOffset (copyAt j) = j.val := by
  unfold copyAt
  split_ifs with zero
  · simp only [LayerArray.copyOffset, zero]
  · simp only [LayerArray.copyOffset]
    omega

theorem copyAt_none {h : ℕ} (j : Fin (h+1)) (zero : j.val = 0) : copyAt j = none := by
  simp only [copyAt, zero, ↓reduceDIte]

structure Sources {V h : ℕ} (z : Fin V → Fin h → ℚ) (B : ℕ) (initial : Memory ℚ) : Prop where
  safe : Bounded (sourceBits B) initial
  originals : ∀ (v : Fin V) (i : Fin h), initial.data (sourceBase h v+i.val) = z v i
  proportions : ∀ (v : Fin V) (i : Fin h) (j : Fin (h+1)),
    initial.data (copyBase V h v+i.val*(h+1)+j.val) = RationalCopies.proportion (z v) i (copyAt j)
  endpoints : ∀ (v : Fin V) k, k ≤ h → initial.data (sortedBase V h v+k) = rationalAt (z v) k

structure Stable (V h B : ℕ) (initial s : Memory ℚ) : Prop where
  safe : Bounded (workBits B) s
  source_frame : ∀ j, 3 ≤ j → j < nodeBase V h → s.data j = initial.data j

theorem Sources.stable {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ} {initial : Memory ℚ}
    (sources : Sources z B initial) : Stable V h B initial initial :=
  ⟨sources.safe.mono (by unfold workBits; omega), fun _ _ _ => rfl⟩

theorem original_range {V h : ℕ} (v : Fin V) (i : Fin h) :
    3 ≤ sourceBase h v+i.val ∧ sourceBase h v+i.val < nodeBase V h := by
  refine ⟨by unfold sourceBase; omega, ?_⟩
  exact (source_before v i).trans_le (sortedBase_mono V h (Nat.zero_le V))

theorem proportion_range {V h : ℕ} (v : Fin V) (i : Fin h) (j : Fin (h+1)) :
    3 ≤ copyBase V h v+i.val*(h+1)+j.val ∧
      copyBase V h v+i.val*(h+1)+j.val < nodeBase V h := by
  refine ⟨by unfold copyBase LayerSegment.proportionBase sortedBase; omega, ?_⟩
  have within := (copy_entry_lt_next (V := V) v.val i (copyAt j)).trans_le
    (sortedBase_mono V h v.isLt)
  simpa only [copyAt_offset, nodeBase] using within

theorem endpoint_range {V h : ℕ} (v : Fin V) (k : ℕ) (within : k ≤ h) :
    3 ≤ sortedBase V h v+k ∧ sortedBase V h v+k < nodeBase V h := by
  exact ⟨by unfold sortedBase; omega,
    (sorted_entry_lt_next V h v k within).trans_le (sortedBase_mono V h v.isLt)⟩

theorem output_low (mode : Mode) (V h v i j : ℕ) : 3 ≤ destination mode V h v i j := by
  cases mode <;> dsimp [destination, nodeAddress, openingAddress, openingBase, nodeBase, sortedBase] <;> omega

theorem Sources.of_layer_invariant {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ}
    {initial final : Memory ℚ} (encoding : Encoding z B initial)
    (inv : Invariant z B initial 0 final) : Sources z B final := by
  refine ⟨inv.safe, inv.originals encoding, ?_, ?_⟩
  · intro v i j
    simpa only [copyAt_offset] using
      inv.proportions v (by simpa only [Nat.sub_zero] using v.isLt) i (copyAt j)
  · intro v k hk
    exact inv.endpoints v (by simpa only [Nat.sub_zero] using v.isLt) k hk

end BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates
