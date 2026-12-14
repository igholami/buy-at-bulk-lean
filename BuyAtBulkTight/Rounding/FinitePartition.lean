import BuyAtBulkTight.Rounding.FiniteQuantile
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite breakpoint partitions

All averaging below uses finitely many interval lengths. No measure or
integral is introduced. The clipped-interval estimate is the finite
disjointness argument used to charge quantile atoms.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators

structure FinitePartition (a b : ℝ) where
  count : ℕ
  point : ℕ → ℝ
  increasing : ∀ i j, i < j → j ≤ count → point i < point j
  first : point 0 = a
  last : point count = b

namespace FinitePartition
variable {a b : ℝ} (T : FinitePartition a b)

def left (j : Fin T.count) : ℝ := T.point j.val
def right (j : Fin T.count) : ℝ := T.point (j.val + 1)
def width (j : Fin T.count) : ℝ := T.right j - T.left j

theorem width_pos (j : Fin T.count) : 0 < T.width j :=
  sub_pos.mpr (T.increasing j.val (j.val + 1) (Nat.lt_succ_self _) j.isLt)

theorem point_bounds (j : ℕ) (hj : j ≤ T.count) : a ≤ T.point j ∧ T.point j ≤ b := by
  constructor
  · calc
      a = T.point 0 := T.first.symm
      _ ≤ T.point j := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact le_rfl
        · exact (T.increasing 0 j hpos hj).le
  · calc
      T.point j ≤ T.point T.count := by
        rcases lt_or_eq_of_le hj with hlt | rfl
        · exact (T.increasing j T.count hlt le_rfl).le
        · exact le_rfl
      _ = b := T.last

theorem point_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T.count) : T.point i ≤ T.point j := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact (T.increasing i j hlt hj).le
  · exact le_rfl

theorem no_point_between (j : Fin T.count) (k : ℕ) (hk : k ≤ T.count) :
    ¬ (T.left j < T.point k ∧ T.point k < T.right j) := by
  intro h
  by_cases hkj : k ≤ j.val
  · exact (not_lt_of_ge (T.point_mono hkj j.isLt.le)) h.1
  · have hjk : j.val + 1 ≤ k := by omega
    exact (not_lt_of_ge (T.point_mono hjk hk)) h.2

theorem sum_adjacent (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j + 1) - f j)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem sum_width : (∑ j, T.width j) = b - a := by
  change (∑ j : Fin T.count, (T.point (j.val + 1) - T.point j.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => T.point (j + 1) - T.point j), sum_adjacent, T.first, T.last]

/-- The width of any selected subcollection of intervals lying in
`[lo,hi]` is at most `hi-lo`. Clipping gives a telescoping proof. -/
theorem selected_width_le (selected : Finset (Fin T.count)) (lo hi : ℝ) (hlh : lo ≤ hi)
    (inside : ∀ j ∈ selected, lo ≤ T.left j ∧ T.right j ≤ hi) :
    (∑ j ∈ selected, T.width j) ≤ hi - lo := by
  let clip : ℝ → ℝ := fun x => max lo (min hi x)
  have hmono : Monotone clip := fun _ _ hxy => max_le_max le_rfl (min_le_min le_rfl hxy)
  have hclip (x : ℝ) (hx : lo ≤ x) (hx' : x ≤ hi) : clip x = x := by
    simp [clip, min_eq_right hx', max_eq_right hx]
  have hstep (j : Fin T.count) : 0 ≤ clip (T.right j) - clip (T.left j) :=
    sub_nonneg.mpr (hmono (le_of_lt (T.increasing _ _ (Nat.lt_succ_self _) j.isLt)))
  calc
    _ = ∑ j ∈ selected, (clip (T.right j) - clip (T.left j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hinside := inside j hj
      have hlr : T.left j ≤ T.right j := le_of_lt (T.increasing j.val (j.val + 1) (Nat.lt_succ_self _) j.isLt)
      rw [hclip (T.right j) (hinside.1.trans hlr) hinside.2,
        hclip (T.left j) hinside.1 (hlr.trans hinside.2)]
      rfl
    _ ≤ ∑ j : Fin T.count, (clip (T.right j) - clip (T.left j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hstep j)
    _ = clip b - clip a := by
      change (∑ j : Fin T.count, (clip (T.point (j.val + 1)) - clip (T.point j.val))) = _
      rw [Fin.sum_univ_eq_sum_range (fun j => clip (T.point (j + 1)) - clip (T.point j)),
        sum_adjacent (fun j => clip (T.point j)), T.first, T.last]
    _ ≤ hi - lo := by
      have hb : clip b ≤ hi := max_le hlh (min_le_left _ _)
      have ha : lo ≤ clip a := le_max_left _ _
      linarith

theorem reciprocal_width_le_log (ha : 0 < a) (j : Fin T.count) :
    T.width j / T.right j ≤ Real.log (T.right j) - Real.log (T.left j) := by
  have hleft : 0 < T.left j := ha.trans_le (T.point_bounds j.val j.isLt.le).1
  have hright : 0 < T.right j := hleft.trans (T.increasing _ _ (Nat.lt_succ_self _) j.isLt)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hleft hright)
  rw [Real.log_div hleft.ne' hright.ne'] at hlog
  unfold width
  rw [sub_div, div_self hright.ne']
  linarith

theorem reciprocal_sum_le_log (ha : 0 < a) :
    (∑ j, T.width j / T.right j) ≤ Real.log b - Real.log a := by
  calc
    _ ≤ ∑ j, (Real.log (T.right j) - Real.log (T.left j)) :=
      Finset.sum_le_sum (fun j _ => T.reciprocal_width_le_log ha j)
    _ = _ := by
      change (∑ j : Fin T.count, (Real.log (T.point (j.val + 1)) - Real.log (T.point j.val))) = _
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.log (T.point (j + 1)) - Real.log (T.point j)),
        sum_adjacent (fun j => Real.log (T.point j)), T.first, T.last]

end FinitePartition

/-- Sorting any finite breakpoint set produces a finite partition that
contains every supplied breakpoint. -/
theorem exists_partition_of_finset (S : Finset ℝ) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hbounded : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    ∃ T : FinitePartition a b, ∀ x ∈ S, ∃ k ≤ T.count, T.point k = x := by
  classical
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
  let n := S.card - 1
  have hlen : S.card = n + 1 := by dsimp [n]; omega
  let e := S.orderEmbOfFin hlen
  have he (x : S) : e ((S.orderIsoOfFin hlen).symm x) = x.val := by
    change ((S.orderIsoOfFin hlen) ((S.orderIsoOfFin hlen).symm x)).val = x.val
    rw [OrderIso.apply_symm_apply]
  let point : ℕ → ℝ := fun k => e ⟨min k n, by omega⟩
  have hfirst : point 0 = a := by
    apply le_antisymm
    · have hm := e.monotone (Fin.zero_le ((S.orderIsoOfFin hlen).symm ⟨a, ha⟩))
      rw [he] at hm
      change e ⟨0, Nat.zero_lt_succ n⟩ ≤ a
      exact hm
    · exact (hbounded _ (S.orderEmbOfFin_mem hlen _)).1
  have hlast : point n = b := by
    apply le_antisymm
    · exact (hbounded _ (S.orderEmbOfFin_mem hlen _)).2
    · have hidx : (S.orderIsoOfFin hlen).symm ⟨b, hb⟩ ≤ (⟨n, Nat.lt_succ_self _⟩ : Fin (n + 1)) := by
        exact Fin.le_last _
      have hm := e.monotone hidx
      rw [he] at hm
      simpa only [point, min_self] using hm
  refine ⟨⟨n, point, ?_, hfirst, hlast⟩, ?_⟩
  · intro i j hij hj
    have hi : i ≤ n := by omega
    dsimp [point]
    simpa only [Nat.min_eq_left hi, Nat.min_eq_left hj] using
      e.strictMono (show (⟨i, by omega⟩ : Fin (n + 1)) < ⟨j, by omega⟩ from hij)
  · intro x hx
    let k := (S.orderIsoOfFin hlen).symm ⟨x, hx⟩
    have hk : k.val ≤ n := by have := k.isLt; omega
    refine ⟨k.val, hk, ?_⟩
    change e ⟨min k.val n, _⟩ = x
    simpa only [Nat.min_eq_left hk] using he ⟨x, hx⟩

end BuyAtBulkTight.Rounding
