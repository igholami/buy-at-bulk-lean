import BuyAtBulkTight.LowerBound.DyadicIntervals
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Parameters and positions in the edge-gap instance

Levels are indexed as in the manuscript: level `j` has `2^j` sources and
half-cell width `2^(m-j-1)`. Cell coordinates are natural numbers; all bounds
needed to place them in a finite path are proved here.
-/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators

abbrev Request (m : ℕ) := (j : Fin m) × Fin (2 ^ j.val)
abbrev Choice (u : ℕ) := Fin (2 ^ u)

def halfScale {m : ℕ} (i : Request m) : ℕ := m - i.1.val - 1

def halfWidth {m : ℕ} (i : Request m) : ℕ := 2 ^ halfScale i

def pathSize (m u : ℕ) : ℕ := 2 ^ u * 2 ^ m

def cellIndex {m u : ℕ} (i : Request m) (c : Choice u) : ℕ :=
  i.2.val * 2 ^ u + c.val

def leftPosition {m u : ℕ} (i : Request m) (c : Choice u) : ℕ :=
  (2 * cellIndex i c) * halfWidth i

def midPosition {m u : ℕ} (i : Request m) (c : Choice u) : ℕ :=
  (2 * cellIndex i c + 1) * halfWidth i

def rightPosition {m u : ℕ} (i : Request m) (c : Choice u) : ℕ :=
  (2 * cellIndex i c + 2) * halfWidth i

theorem halfScale_lt {m : ℕ} (i : Request m) : halfScale i < m := by
  have hi := i.1.isLt
  dsimp [halfScale]
  omega

theorem level_add_halfScale {m : ℕ} (i : Request m) :
    i.1.val + halfScale i + 1 = m := by
  have hi := i.1.isLt
  dsimp [halfScale]
  omega

@[simp] theorem halfWidth_pos {m : ℕ} (i : Request m) : 0 < halfWidth i := by
  unfold halfWidth
  positivity

theorem level_weight {m : ℕ} (i : Request m) :
    2 ^ i.1.val * halfWidth i = 2 ^ (m - 1) := by
  dsimp [halfWidth]
  rw [← pow_add]
  congr 1
  have hi := i.1.isLt
  dsimp [halfScale]
  omega

theorem level_path_size {m : ℕ} (i : Request m) :
    (2 * 2 ^ i.1.val) * halfWidth i = 2 ^ m := by
  rw [mul_assoc, level_weight]
  have hm : 0 < m := Nat.zero_lt_of_lt i.1.isLt
  conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  ring

theorem cellIndex_lt {m u : ℕ} (i : Request m) (c : Choice u) :
    cellIndex i c < 2 ^ i.1.val * 2 ^ u := by
  have hi := i.2.isLt
  have hc := c.isLt
  have hm := Nat.mul_le_mul_right (2 ^ u) (show i.2.val + 1 ≤ 2 ^ i.1.val by omega)
  dsimp [cellIndex]
  nlinarith

theorem rightPosition_le {m u : ℕ} (i : Request m) (c : Choice u) :
    rightPosition i c ≤ pathSize m u := by
  have hc := cellIndex_lt i c
  have hmul := Nat.mul_le_mul_right (2 * halfWidth i)
    (show cellIndex i c + 1 ≤ 2 ^ i.1.val * 2 ^ u by omega)
  have heq := level_path_size i
  have heq' := congrArg (fun x : ℕ => 2 ^ u * x) heq
  dsimp [rightPosition, pathSize]
  nlinarith

theorem left_lt_mid {m u : ℕ} (i : Request m) (c : Choice u) :
    leftPosition i c < midPosition i c := by
  have ht := halfWidth_pos i
  dsimp [leftPosition, midPosition]
  nlinarith

theorem mid_lt_right {m u : ℕ} (i : Request m) (c : Choice u) :
    midPosition i c < rightPosition i c := by
  have ht := halfWidth_pos i
  dsimp [midPosition, rightPosition]
  nlinarith

theorem leftPosition_lt {m u : ℕ} (i : Request m) (c : Choice u) :
    leftPosition i c < pathSize m u + 1 := by
  have h₁ := left_lt_mid i c
  have h₂ := mid_lt_right i c
  have h₃ := rightPosition_le i c
  omega

theorem midPosition_lt {m u : ℕ} (i : Request m) (c : Choice u) :
    midPosition i c < pathSize m u + 1 := by
  have h₂ := mid_lt_right i c
  have h₃ := rightPosition_le i c
  omega

theorem midPosition_injective {m u : ℕ} (i : Request m) :
    Function.Injective (midPosition (u := u) i) := by
  intro c d h
  have ht := halfWidth_pos i
  have hc : c.val = d.val := by
    dsimp [midPosition, cellIndex] at h
    nlinarith
  exact Fin.ext hc

/-- The left or right half-cell selected by a route. -/
def witness {m u : ℕ} (i : Request m) (c : Choice u) (right : Bool) : DyadicInterval where
  scale := halfScale i
  index := 2 * cellIndex i c + if right then 1 else 0

@[simp] theorem witness_width {m u : ℕ} (i : Request m) (c : Choice u) (right : Bool) :
    (witness i c right).width = halfWidth i := rfl

@[simp] theorem witness_scale {m u : ℕ} (i : Request m) (c : Choice u) (right : Bool) :
    (witness i c right).scale = halfScale i := rfl

theorem witness_within_path {m u : ℕ} (i : Request m) (c : Choice u) (right : Bool) :
    (witness i c right).edges ⊆ Finset.range (pathSize m u) := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := mem_aligned.mp hx
  have hr := rightPosition_le i c
  apply Finset.mem_range.mpr
  cases right <;> simp only [witness, Bool.false_eq_true, ite_false, ite_true, DyadicInterval.edges, DyadicInterval.width] at hhi
  · dsimp [rightPosition, halfWidth] at hr
    nlinarith
  · dsimp [rightPosition, halfWidth] at hr
    nlinarith

end BuyAtBulkTight.LowerBound.EdgeGap
