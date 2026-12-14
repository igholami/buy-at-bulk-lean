import BuyAtBulkTight.Rounding.CenterPathGeometry
import BuyAtBulkTight.Spanner.TreeFamily

set_option autoImplicit false

/-!
# Price-unimodal path families

An indexed path may have unequal numbers of vertices on the two sides of its
designated middle edge. Occurrence positions are retained even when several
positions represent the same priced point. The only price assumptions are
strict increase from either end to the middle and equality of the two middle
prices. We prove, from the actual path graph, the local bottleneck criterion
used by the sharp spanner construction.
-/

namespace BuyAtBulkTight.Spanner

open SimpleGraph

/-- The two tail lengths count vertices strictly outside the middle edge. -/
structure IndexedPathFamily (C : Type) where
  count : ℕ
  leftTail : Fin count → ℕ
  rightTail : Fin count → ℕ
  occurrence : (t : Fin count) → Fin (leftTail t + rightTail t + 2) → C
  label : Fin count → ℝ

namespace IndexedPathFamily

variable {C : Type} (F : IndexedPathFamily C)

abbrev Position (t : Fin F.count) := Fin (F.leftTail t + F.rightTail t + 2)

def middleLeft (t : Fin F.count) : F.Position t :=
  ⟨F.leftTail t, by omega⟩

def middleRight (t : Fin F.count) : F.Position t :=
  ⟨F.leftTail t + 1, by omega⟩

/-- The middle edge separates its two endpoint occurrences. -/
def SameSide (t : Fin F.count) (x y : F.Position t) : Prop :=
  (x.val ≤ F.leftTail t ∧ y.val ≤ F.leftTail t) ∨
    (F.leftTail t < x.val ∧ F.leftTail t < y.val)

/-- Prices increase strictly from both ends toward equal middle peaks. -/
structure UnimodalPrices (price : C → ℝ) : Prop where
  left_strict : ∀ t (x y : F.Position t), x.val < y.val →
    y.val ≤ F.leftTail t → price (F.occurrence t x) < price (F.occurrence t y)
  right_strict : ∀ t (x y : F.Position t), F.leftTail t < x.val →
    x.val < y.val → price (F.occurrence t y) < price (F.occurrence t x)
  middle_equal : ∀ t,
    price (F.occurrence t (F.middleLeft t)) =
      price (F.occurrence t (F.middleRight t))

theorem path_isTree (t : Fin F.count) :
    (pathGraph (F.leftTail t + F.rightTail t + 2)).IsTree := by
  refine ⟨?_, BuyAtBulkTight.Rounding.pathGraph_acyclic _⟩
  convert pathGraph_connected (F.leftTail t + F.rightTail t + 1) using 1

/-- Actual occurrence paths, with an independently supplied rounded label. -/
def toTreeFamily (rounded : Fin F.count → ℝ) : TreeFamily C where
  count := F.count
  occCount t := F.leftTail t + F.rightTail t + 2
  graph t := pathGraph (F.leftTail t + F.rightTail t + 2)
  isTree := F.path_isTree
  occurrence := F.occurrence
  label := rounded

theorem price_le_middle (price : C → ℝ) (hp : F.UnimodalPrices price)
    (t : Fin F.count) (x : F.Position t) :
    price (F.occurrence t x) ≤ price (F.occurrence t (F.middleLeft t)) := by
  by_cases hx : x.val ≤ F.leftTail t
  · rcases lt_or_eq_of_le hx with hlt | heq
    · exact (hp.left_strict t x (F.middleLeft t) hlt le_rfl).le
    · have he : x = F.middleLeft t := Fin.ext heq
      exact le_of_eq (congrArg (fun z => price (F.occurrence t z)) he)
  · have hx' : F.leftTail t < x.val := Nat.lt_of_not_ge hx
    rw [hp.middle_equal t]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hx') with heq | hlt
    · have he : F.middleRight t = x := Fin.ext heq
      exact le_of_eq (congrArg (fun z => price (F.occurrence t z)) he.symm)
    · exact (hp.right_strict t (F.middleRight t) x (by simp [middleRight]) hlt).le

theorem crossing_middle_le_bottleneck (price : C → ℝ)
    (hp : F.UnimodalPrices price) (t : Fin F.count)
    {x y : F.Position t}
    (w : (pathGraph (F.leftTail t + F.rightTail t + 2)).Walk x y)
    (hxy : ¬ F.SameSide t x y) :
    price (F.occurrence t (F.middleLeft t)) ≤
      walkBottleneck (price ∘ F.occurrence t) w := by
  have hedge : ∀ u v : F.Position t,
      u.val = F.leftTail t → v.val = F.leftTail t + 1 →
      price (F.occurrence t (F.middleLeft t)) ≤
        min ((price ∘ F.occurrence t) u) ((price ∘ F.occurrence t) v) := by
    intro u v hu hv
    have heu : u = F.middleLeft t := Fin.ext hu
    have hev : v = F.middleRight t := Fin.ext hv
    simp only [heu, hev, Function.comp_apply, ← hp.middle_equal t, min_self, le_refl]
  by_cases hx : x.val ≤ F.leftTail t
  · have hy : F.leftTail t < y.val := by
      by_contra h
      exact hxy (Or.inl ⟨hx, le_of_not_gt h⟩)
    exact BuyAtBulkTight.Rounding.cut_price_le_walkBottleneck
      (price ∘ F.occurrence t) w hx hy hedge
  · have hx' : F.leftTail t < x.val := Nat.lt_of_not_ge hx
    have hy : y.val ≤ F.leftTail t := by
      by_contra h
      exact hxy (Or.inr ⟨hx', Nat.lt_of_not_ge h⟩)
    exact BuyAtBulkTight.Rounding.cut_price_le_walkBottleneck_reverse
      (price ∘ F.occurrence t) w hx' hy hedge

/-- Crossing the middle edge dominates both endpoint prices, independently
of how many occurrences of a point appear elsewhere in the family. -/
theorem crossing_endpoints_le_bottleneck (rounded : Fin F.count → ℝ)
    (price : C → ℝ) (hp : F.UnimodalPrices price)
    (e : (F.toTreeFamily rounded).Link)
    (hxy : ¬ F.SameSide e.1 e.2.1 e.2.2) :
    price ((F.toTreeFamily rounded).source e) ≤
        (F.toTreeFamily rounded).bottleneck price e ∧
      price ((F.toTreeFamily rounded).target e) ≤
        (F.toTreeFamily rounded).bottleneck price e := by
  have hmiddle := F.crossing_middle_le_bottleneck price hp e.1
    (uniqueTreePath ((F.toTreeFamily rounded).isTree e.1) e.2.1 e.2.2) hxy
  exact ⟨(F.price_le_middle price hp e.1 e.2.1).trans hmiddle,
    (F.price_le_middle price hp e.1 e.2.2).trans hmiddle⟩

/-- The strict-endpoint condition needed by the sharp spanner is derived
from the manuscript's price-unimodal path hypothesis. -/
theorem sameSide_of_strict_bottleneck (rounded : Fin F.count → ℝ)
    (price : C → ℝ) (hp : F.UnimodalPrices price)
    (e : (F.toTreeFamily rounded).Link)
    (hstrict : (F.toTreeFamily rounded).bottleneck price e <
        price ((F.toTreeFamily rounded).source e) ∨
      (F.toTreeFamily rounded).bottleneck price e <
        price ((F.toTreeFamily rounded).target e)) :
    F.SameSide e.1 e.2.1 e.2.2 := by
  by_contra h
  obtain ⟨hx, hy⟩ := F.crossing_endpoints_le_bottleneck rounded price hp e h
  rcases hstrict with hstrict | hstrict
  · exact (not_lt_of_ge hx) hstrict
  · exact (not_lt_of_ge hy) hstrict

/-- The manuscript separates only successive distinct positive labels.
Zero labels stay zero, and rounding never decreases an original label. -/
structure RoundedLabels (rounded : Fin F.count → ℝ) : Prop where
  label_nonneg : ∀ t, 0 ≤ F.label t
  dominates : ∀ t, F.label t ≤ rounded t
  zero : ∀ t, F.label t = 0 → rounded t = 0
  successive : ∀ s t, 0 < rounded s → rounded s < rounded t →
    (∀ q, ¬ (rounded s < rounded q ∧ rounded q < rounded t)) →
      6 * rounded s ≤ rounded t

theorem RoundedLabels.nonneg {F : IndexedPathFamily C} {rounded : Fin F.count → ℝ}
    (h : F.RoundedLabels rounded) (t : Fin F.count) : 0 ≤ rounded t :=
  (h.label_nonneg t).trans (h.dominates t)

/-- For a finite label set, successive separation implies the pairwise
separation consumed by the constructed spanner. -/
theorem RoundedLabels.spacing {F : IndexedPathFamily C} {rounded : Fin F.count → ℝ}
    (h : F.RoundedLabels rounded) (s t : Fin F.count)
    (hst : rounded s < rounded t) : 6 * rounded s ≤ rounded t := by
  classical
  by_cases hs : 0 < rounded s
  · let above : Finset (Fin F.count) :=
      Finset.univ.filter (fun q => rounded s < rounded q)
    have ht : t ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image above rounded ⟨t, ht⟩
    have hsq : rounded s < rounded q := (Finset.mem_filter.mp hq).2
    have hadj : ∀ r, ¬ (rounded s < rounded r ∧ rounded r < rounded q) := by
      intro r hr
      exact (not_lt_of_ge (hmin r (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hr.1⟩))) hr.2
    exact (h.successive s q hs hsq hadj).trans (hmin t ht)
  · have hs0 : rounded s = 0 := le_antisymm (le_of_not_gt hs) (h.nonneg s)
    rw [hs0, mul_zero]
    exact h.nonneg t

/-- Input link lengths are stated using original labels, before rounding.
The same-side condition is a condition on occurrence positions, not on point
identities. No route or spanner bound occurs in these local hypotheses. -/
structure LocalGeometry (rounded : Fin F.count → ℝ)
    (price allowance : C → ℝ)
    (length : (F.toTreeFamily rounded).Link → ℝ) : Prop where
  price_nonneg : ∀ c, 0 ≤ price c
  unimodal : F.UnimodalPrices price
  allowance_nonneg : ∀ c, 0 ≤ allowance c
  allowance_le : ∀ t x, allowance (F.occurrence t x) ≤ F.label t
  length_nonneg : ∀ e, 0 ≤ length e
  length_le : ∀ e, length e ≤
    allowance ((F.toTreeFamily rounded).source e) + 3 * F.label e.1 +
      allowance ((F.toTreeFamily rounded).target e)
  same_side_length_le : ∀ e, F.SameSide e.1 e.2.1 e.2.2 →
    length e ≤ allowance ((F.toTreeFamily rounded).source e) +
      2 * F.label e.1 + allowance ((F.toTreeFamily rounded).target e)

theorem LocalGeometry.rounded_allowance {F : IndexedPathFamily C} {rounded : Fin F.count → ℝ}
    {price allowance : C → ℝ} {length : (F.toTreeFamily rounded).Link → ℝ}
    (h : F.LocalGeometry rounded price allowance length)
    (hr : F.RoundedLabels rounded) (t : Fin F.count) (x : F.Position t) :
    allowance (F.occurrence t x) ≤ (F.toTreeFamily rounded).label t :=
  (h.allowance_le t x).trans (hr.dominates t)

theorem LocalGeometry.rounded_length {F : IndexedPathFamily C} {rounded : Fin F.count → ℝ}
    {price allowance : C → ℝ} {length : (F.toTreeFamily rounded).Link → ℝ}
    (h : F.LocalGeometry rounded price allowance length)
    (hr : F.RoundedLabels rounded) (e : (F.toTreeFamily rounded).Link) :
    length e ≤ 3 * (F.toTreeFamily rounded).label e.1 +
      allowance ((F.toTreeFamily rounded).source e) +
        allowance ((F.toTreeFamily rounded).target e) := by
  have hlen := h.length_le e
  have hround := hr.dominates e.1
  change length e ≤ 3 * rounded e.1 + _ + _
  linarith

theorem LocalGeometry.rounded_short_length {F : IndexedPathFamily C} {rounded : Fin F.count → ℝ}
    {price allowance : C → ℝ} {length : (F.toTreeFamily rounded).Link → ℝ}
    (h : F.LocalGeometry rounded price allowance length)
    (hr : F.RoundedLabels rounded) (e : (F.toTreeFamily rounded).Link)
    (hstrict : (F.toTreeFamily rounded).bottleneck price e <
        price ((F.toTreeFamily rounded).source e) ∨
      (F.toTreeFamily rounded).bottleneck price e <
        price ((F.toTreeFamily rounded).target e)) :
    length e ≤ 2 * (F.toTreeFamily rounded).label e.1 +
      allowance ((F.toTreeFamily rounded).source e) +
        allowance ((F.toTreeFamily rounded).target e) := by
  have hs := F.sameSide_of_strict_bottleneck rounded price h.unimodal e hstrict
  have hlen := h.same_side_length_le e hs
  have hround := hr.dominates e.1
  change length e ≤ 2 * rounded e.1 + _ + _
  linarith

end IndexedPathFamily
end BuyAtBulkTight.Spanner
