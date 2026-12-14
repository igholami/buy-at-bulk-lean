import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aligned dyadic intervals of paid edges

An interval is the finite set of its left edge endpoints. Thus adjacent
intervals are disjoint even when the corresponding vertex intervals meet.
This module contains the arithmetic nesting argument used by the new edge
integrality-gap construction.
-/

namespace BuyAtBulkTight.LowerBound

open scoped BigOperators

/-- `aligned w a` is block `a` in the partition into blocks of `w` edges. -/
def aligned (w a : ℕ) : Finset ℕ := Finset.Ico (a * w) ((a + 1) * w)

@[simp] theorem mem_aligned {x w a : ℕ} :
    x ∈ aligned w a ↔ a * w ≤ x ∧ x < (a + 1) * w := by
  simp [aligned]

@[simp] theorem card_aligned (w a : ℕ) : (aligned w a).card = w := by
  simp [aligned, Nat.add_mul]

/-- An aligned smaller block cannot straddle the boundary of a larger block
whose width is a multiple of the smaller width. -/
theorem aligned_subset_of_common_point {w W a b x : ℕ}
    (hw : 0 < w) (hdiv : w ∣ W)
    (hx : x ∈ aligned w a) (hy : x ∈ aligned W b) :
    aligned w a ⊆ aligned W b := by
  obtain ⟨k, rfl⟩ := hdiv
  obtain ⟨hxa, hax⟩ := mem_aligned.mp hx
  obtain ⟨hxb, hbx⟩ := mem_aligned.mp hy
  have hlow : b * k ≤ a := by
    by_contra h
    have hi : a + 1 ≤ b * k := by omega
    have hm := Nat.mul_le_mul_right w hi
    nlinarith
  have hupp : a + 1 ≤ (b + 1) * k := by
    by_contra h
    have hi : (b + 1) * k ≤ a := by omega
    have hm := Nat.mul_le_mul_right w hi
    nlinarith
  intro y hy
  obtain ⟨hyl, hyu⟩ := mem_aligned.mp hy
  apply mem_aligned.mpr
  constructor
  · have hm := Nat.mul_le_mul_right w hlow
    nlinarith
  · have hm := Nat.mul_le_mul_right w hupp
    nlinarith

/-- Equal-width aligned blocks are disjoint unless they are identical. -/
theorem aligned_disjoint {w a b : ℕ} (hab : a ≠ b) :
    Disjoint (aligned w a) (aligned w b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hxa, hax⟩ := mem_aligned.mp hx
  obtain ⟨hxb, hbx⟩ := mem_aligned.mp hy
  have hw : 0 < w := by nlinarith
  rcases lt_or_gt_of_ne hab with h | h
  · have hm := Nat.mul_le_mul_right w (show a + 1 ≤ b by omega)
    nlinarith
  · have hm := Nat.mul_le_mul_right w (show b + 1 ≤ a by omega)
    nlinarith

/-- A dyadic interval has a scale and a nonnegative block index. -/
structure DyadicInterval where
  scale : ℕ
  index : ℕ
  deriving DecidableEq

namespace DyadicInterval

def width (I : DyadicInterval) : ℕ := 2 ^ I.scale

def edges (I : DyadicInterval) : Finset ℕ := aligned I.width I.index

@[simp] theorem width_pos (I : DyadicInterval) : 0 < I.width := by
  simp [width]

@[simp] theorem card_edges (I : DyadicInterval) : I.edges.card = I.width :=
  card_aligned _ _

theorem edges_nonempty (I : DyadicInterval) : I.edges.Nonempty := by
  apply Finset.card_pos.mp
  simpa using I.width_pos

theorem width_dvd_of_scale_le {I J : DyadicInterval} (h : I.scale ≤ J.scale) :
    I.width ∣ J.width := by
  refine ⟨2 ^ (J.scale - I.scale), ?_⟩
  dsimp [width]
  rw [← pow_add]
  congr 1
  omega

theorem subset_of_common_point_of_scale_le {I J : DyadicInterval}
    (h : I.scale ≤ J.scale) {x : ℕ} (hx : x ∈ I.edges) (hy : x ∈ J.edges) :
    I.edges ⊆ J.edges :=
  aligned_subset_of_common_point I.width_pos (width_dvd_of_scale_le h) hx hy

/-- The dyadic laminarity statement in the paper, with no assumption about
which intervals arise as route witnesses. -/
theorem nested_of_common_point {I J : DyadicInterval} {x : ℕ}
    (hx : x ∈ I.edges) (hy : x ∈ J.edges) :
    I.edges ⊆ J.edges ∨ J.edges ⊆ I.edges := by
  rcases le_total I.scale J.scale with h | h
  · exact Or.inl (subset_of_common_point_of_scale_le h hx hy)
  · exact Or.inr (subset_of_common_point_of_scale_le h hy hx)

theorem edges_eq_of_scale_eq_of_common_point {I J : DyadicInterval}
    (h : I.scale = J.scale) {x : ℕ} (hx : x ∈ I.edges) (hy : x ∈ J.edges) :
    I.edges = J.edges := by
  apply Finset.Subset.antisymm
  · exact subset_of_common_point_of_scale_le h.le hx hy
  · exact subset_of_common_point_of_scale_le h.ge hy hx

/-- The geometric contribution of all scales at most `s` is strictly less
than twice the largest width. -/
theorem sum_widths (s : ℕ) : (∑ e ∈ Finset.range (s + 1), 2 ^ e) = 2 ^ (s + 1) - 1 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hpow : 0 < 2 ^ (s + 1) := by positivity
    omega

theorem sum_widths_lt_twice (s : ℕ) :
    (∑ e ∈ Finset.range (s + 1), 2 ^ e) < 2 * 2 ^ s := by
  rw [sum_widths, pow_succ]
  have hpow : 0 < 2 ^ s := by positivity
  omega

end DyadicInterval
end BuyAtBulkTight.LowerBound
