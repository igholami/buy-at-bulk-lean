import BuyAtBulkTight.LowerBound.EdgeParameters

/-!
# No short connector inside an open cell

The only source connector of level at most `j` that can touch the interior
of a level-`j` cell belongs to that cell's own source. Root connectors of
level at most `j` touch no point in the interior. These facts are independent
of a route or a purchased network.
-/

namespace BuyAtBulkTight.LowerBound.EdgeGap

private theorem even_multiple_not_inside {t a b : ℕ} (ht : 0 < t) :
    ¬ ((2 * a) * t < (2 * b) * t ∧ (2 * b) * t < (2 * a + 2) * t) := by
  rintro ⟨hlo, hhi⟩
  by_cases hba : b ≤ a
  · have hmul := Nat.mul_le_mul_right (2 * t) hba
    nlinarith
  · have hab : a + 1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_right (2 * t) hab
    nlinarith

private theorem odd_multiple_inside {t a b : ℕ} (ht : 0 < t)
    (hlo : (2 * a) * t < (2 * b + 1) * t)
    (hhi : (2 * b + 1) * t < (2 * a + 2) * t) : b = a := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hmul := Nat.mul_le_mul_right (2 * t) (show b + 1 ≤ a by omega)
    nlinarith
  · have hmul := Nat.mul_le_mul_right (2 * t) (show a + 1 ≤ b by omega)
    nlinarith

theorem halfWidth_dvd_of_level_le {m : ℕ} (i k : Request m)
    (h : k.1.val ≤ i.1.val) : halfWidth i ∣ halfWidth k := by
  have hs : halfScale i ≤ halfScale k := by
    dsimp [halfScale]
    omega
  refine ⟨2 ^ (halfScale k - halfScale i), ?_⟩
  dsimp [halfWidth]
  rw [← pow_add]
  congr 1
  omega

theorem twice_halfWidth_dvd_of_level_lt {m : ℕ} (i k : Request m)
    (h : k.1.val < i.1.val) : 2 * halfWidth i ∣ halfWidth k := by
  have hik := i.1.isLt
  have hkk := k.1.isLt
  have hs : halfScale i + 1 ≤ halfScale k := by
    dsimp [halfScale]
    omega
  refine ⟨2 ^ (halfScale k - (halfScale i + 1)), ?_⟩
  have he : halfScale i + 1 + (halfScale k - (halfScale i + 1)) = halfScale k := by omega
  dsimp [halfWidth]
  calc
    2 ^ halfScale k = 2 ^ (halfScale i + 1 + (halfScale k - (halfScale i + 1))) := by rw [he]
    _ = (2 * 2 ^ halfScale i) * 2 ^ (halfScale k - (halfScale i + 1)) := by
      rw [pow_add, pow_succ]
      ring

theorem request_eq_of_level_and_block {m : ℕ} {i k : Request m}
    (hj : i.1.val = k.1.val) (hb : i.2.val = k.2.val) : i = k := by
  rcases i with ⟨j, b⟩
  rcases k with ⟨j', b'⟩
  have hj' : j = j' := Fin.ext hj
  subst j'
  have hb' : b = b' := Fin.ext hb
  subst b'
  rfl

theorem request_eq_of_level_and_cell {m u : ℕ} {i k : Request m}
    {c d : Choice u} (hj : i.1.val = k.1.val)
    (hcell : cellIndex i c = cellIndex k d) : i = k := by
  have hc := c.isLt
  have hd := d.isLt
  have hb : i.2.val = k.2.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hmul := Nat.mul_le_mul_right (2 ^ u) (show i.2.val + 1 ≤ k.2.val by omega)
      dsimp [cellIndex] at hcell
      nlinarith
    · have hmul := Nat.mul_le_mul_right (2 ^ u) (show k.2.val + 1 ≤ i.2.val by omega)
      dsimp [cellIndex] at hcell
      nlinarith
  exact request_eq_of_level_and_block hj hb

/-- Short root connectors attach only at even multiples of the current
half-cell width. -/
theorem root_attachment_not_inside {m u : ℕ} (i k : Request m) (c d : Choice u)
    (hlevel : k.1.val ≤ i.1.val) :
    ¬ (leftPosition i c < leftPosition k d ∧ leftPosition k d < rightPosition i c) := by
  obtain ⟨b, hb⟩ := halfWidth_dvd_of_level_le i k hlevel
  have heq : leftPosition k d = (2 * (cellIndex k d * b)) * halfWidth i := by
    dsimp [leftPosition]
    rw [hb]
    ring
  rw [heq]
  exact even_multiple_not_inside (halfWidth_pos i)

/-- Among all sources with available connectors, only the starting source
can touch the interior of the current cell. -/
theorem source_attachment_inside {m u : ℕ} (i k : Request m) (c d : Choice u)
    (hlevel : k.1.val ≤ i.1.val)
    (hlo : leftPosition i c < midPosition k d)
    (hhi : midPosition k d < rightPosition i c) : k = i := by
  by_cases hstrict : k.1.val < i.1.val
  · obtain ⟨b, hb⟩ := twice_halfWidth_dvd_of_level_lt i k hstrict
    have heq : midPosition k d = (2 * ((2 * cellIndex k d + 1) * b)) * halfWidth i := by
      dsimp [midPosition]
      rw [hb]
      ring
    rw [heq] at hlo hhi
    exact False.elim (even_multiple_not_inside (halfWidth_pos i) ⟨hlo, hhi⟩)
  · have hlev : k.1.val = i.1.val := by omega
    have ht : halfWidth k = halfWidth i := by simp [halfWidth, halfScale, hlev]
    have hcell : cellIndex k d = cellIndex i c := by
      dsimp [leftPosition, rightPosition, midPosition] at hlo hhi
      rw [ht] at hlo hhi
      exact odd_multiple_inside (halfWidth_pos i) hlo hhi
    exact request_eq_of_level_and_cell hlev hcell

end BuyAtBulkTight.LowerBound.EdgeGap
