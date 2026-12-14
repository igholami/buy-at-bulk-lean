import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The potential decrease of a star merge

The old value at a cluster is its largest point price.  An incident candidate
of weight `a v` has an endpoint of at least that price at both ends.  Thus,
when `v` is a leaf of a selected star, its activity is bounded by both its
own old maximum and the center's old maximum.  The lemma below proves the
potential inequality even when the largest old maximum belongs to a leaf.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- Removing any one old maximum from a star still pays the activities of
all its leaves.  In the application the removed value is a largest maximum. -/
theorem star_charge_le_drop (leaves : Finset V) (center omitted : V)
    (m a : V → ℝ) (hc : center ∉ leaves)
    (ho : omitted ∈ insert center leaves)
    (hleaf : ∀ v ∈ leaves, a v ≤ m v)
    (hcenter : ∀ v ∈ leaves, a v ≤ m center) :
    (∑ v ∈ leaves, a v) ≤
      (∑ v ∈ insert center leaves, m v) - m omitted := by
  rw [Finset.sum_insert hc]
  rcases Finset.mem_insert.mp ho with rfl | ho
  · have hsum := Finset.sum_le_sum hleaf
    linarith
  · have hsum : (∑ v ∈ leaves.erase omitted, a v) ≤
        ∑ v ∈ leaves.erase omitted, m v :=
      Finset.sum_le_sum (fun v hv => hleaf v (Finset.mem_of_mem_erase hv))
    have ha := Finset.sum_erase_add leaves a ho
    have hm := Finset.sum_erase_add leaves m ho
    have hc' := hcenter omitted ho
    linarith

/-- A concrete maximum used by the merge update. -/
noncomputable def starMaximum (leaves : Finset V) (center : V)
    (m : V → ℝ) : ℝ :=
  (insert center leaves).sup' (Finset.insert_nonempty _ _) m

theorem starMaximum_attained (leaves : Finset V) (center : V)
    (m : V → ℝ) :
    ∃ v ∈ insert center leaves, starMaximum leaves center m = m v := by
  exact Finset.exists_mem_eq_sup' (Finset.insert_nonempty _ _) m

theorem star_charge_le_potential_decrease (leaves : Finset V) (center : V)
    (m a : V → ℝ) (hc : center ∉ leaves)
    (hleaf : ∀ v ∈ leaves, a v ≤ m v)
    (hcenter : ∀ v ∈ leaves, a v ≤ m center) :
    (∑ v ∈ leaves, a v) ≤
      (∑ v ∈ insert center leaves, m v) - starMaximum leaves center m := by
  obtain ⟨v, hv, heq⟩ := starMaximum_attained leaves center m
  rw [heq]
  exact star_charge_le_drop leaves center v m a hc hv hleaf hcenter

/-- The cost of the bought star is paid by exactly the same decrease. -/
theorem star_cost_le_potential_decrease (leaves : Finset V) (center : V)
    (m a cost : V → ℝ) (hc : center ∉ leaves)
    (hcost : ∀ v ∈ leaves, cost v ≤ a v)
    (hleaf : ∀ v ∈ leaves, a v ≤ m v)
    (hcenter : ∀ v ∈ leaves, a v ≤ m center) :
    (∑ v ∈ leaves, cost v) ≤
      (∑ v ∈ insert center leaves, m v) - starMaximum leaves center m :=
  (Finset.sum_le_sum hcost).trans
    (star_charge_le_potential_decrease leaves center m a hc hleaf hcenter)

/-- Telescoping of the actual potential values, with a separate charge for
the ball purchases at each bucket. -/
theorem bucket_cost_bound (k : ℕ) (potential : ℕ → ℝ)
    (activity mergeCost ballCost : ℕ → ℝ) (gamma : ℝ)
    (hgamma : 0 ≤ gamma) (hfinal : 0 ≤ potential k)
    (hmerge : ∀ j < k, mergeCost j ≤ potential j - potential (j + 1))
    (hactivity : ∀ j < k, activity j ≤ 2 * (potential j - potential (j + 1)))
    (hball : ∀ j < k, ballCost j ≤ gamma * activity j) :
    (∑ j ∈ Finset.range k, (mergeCost j + ballCost j)) ≤
      (1 + 2 * gamma) * potential 0 := by
  have htel : (∑ j ∈ Finset.range k, (potential j - potential (j + 1))) =
      potential 0 - potential k := by
    clear hfinal hmerge hactivity hball
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum : (∑ j ∈ Finset.range k, (mergeCost j + ballCost j)) ≤
      (1 + 2 * gamma) *
        (∑ j ∈ Finset.range k, (potential j - potential (j + 1))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm := hmerge j hj'
    have hb := hball j hj'
    have ha := mul_le_mul_of_nonneg_left (hactivity j hj') hgamma
    linarith
  rw [htel] at hsum
  have hg : 0 ≤ 1 + 2 * gamma := by linarith
  exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith) hg)

end BuyAtBulkTight.Spanner
