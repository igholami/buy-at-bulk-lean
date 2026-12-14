import BuyAtBulkTight.Rounding.RequestLinks
import BuyAtBulkTight.Spanner.TreeCandidates
import BuyAtBulkTight.LowerBound.WalkCut
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The abstract path of center occurrences

The ordinary path graph has a unique path between its occurrence positions.
Every cut between consecutive positions contributes its edge weight to any
walk crossing the cut.  This supplies the required lower bounds on the
tree bottleneck without identifying equal center labels.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open SimpleGraph BuyAtBulkTight.Spanner

def positionOccurrence {k : ℕ} (x : Fin (2 * k + 2)) : CenterOccurrence k :=
  if h : x.val ≤ k then (false, ⟨x.val, by omega⟩)
  else (true, ⟨2 * k + 1 - x.val, by omega⟩)

theorem positionOccurrence_left_inv (k : ℕ) :
    Function.LeftInverse (@positionOccurrence k) (@occurrencePosition k) := by
  rintro ⟨side, level⟩
  have hlevel := level.isLt
  cases side
  · change positionOccurrence (⟨level.val, by omega⟩ : Fin (2 * k + 2)) = (false, level)
    rw [positionOccurrence, dite_eq_left (show level.val ≤ k by omega)]
  · have hnot : ¬ 2 * k + 1 - level.val ≤ k := by omega
    change positionOccurrence (⟨2 * k + 1 - level.val, by omega⟩ : Fin (2 * k + 2)) = (true, level)
    rw [positionOccurrence, dite_eq_right hnot]
    congr 1
    apply Fin.ext
    change 2 * k + 1 - (2 * k + 1 - level.val) = level.val
    omega

theorem positionOccurrence_right_inv (k : ℕ) :
    Function.RightInverse (@positionOccurrence k) (@occurrencePosition k) := by
  intro x
  have hx := x.isLt
  by_cases h : x.val ≤ k
  · simp [positionOccurrence, h, occurrencePosition]
  · rw [positionOccurrence, dite_eq_right h]
    change (⟨2 * k + 1 - (2 * k + 1 - x.val), by omega⟩ : Fin (2 * k + 2)) = x
    apply Fin.ext
    change 2 * k + 1 - (2 * k + 1 - x.val) = x.val
    omega

def occurrenceEquiv (k : ℕ) : CenterOccurrence k ≃ Fin (2 * k + 2) where
  toFun := occurrencePosition
  invFun := positionOccurrence
  left_inv := positionOccurrence_left_inv k
  right_inv := positionOccurrence_right_inv k

theorem pathGraph_walk_crosses_index {n : ℕ} {a b : Fin n}
    (w : (pathGraph n).Walk a b) (k : ℕ) (ha : a.val ≤ k) (hb : k < b.val) :
    ∃ u v : Fin n, u.val = k ∧ v.val = k + 1 ∧ s(u, v) ∈ w.edges := by
  obtain ⟨u, v, _, _, hu, hv, hadj, hedge⟩ := BuyAtBulkTight.LowerBound.walk_crosses_cut
    w {x | x.val ≤ k} ha (not_le_of_gt hb)
  change u.val ≤ k at hu
  change ¬ v.val ≤ k at hv
  rw [pathGraph_adj] at hadj
  refine ⟨u, v, ?_, ?_, hedge⟩ <;> omega

theorem pathGraph_acyclic (n : ℕ) : (pathGraph n).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  apply isBridge_iff_forall_walk_mem_edges.mpr
  intro w
  rcases pathGraph_adj.mp huv with hforward | hbackward
  · obtain ⟨a, b, ha, hb, hedge⟩ := pathGraph_walk_crosses_index w u.val le_rfl (by omega)
    have hau : a = u := Fin.ext ha
    have hbv : b = v := Fin.ext (hb.trans hforward)
    simpa only [hau, hbv] using hedge
  · obtain ⟨a, b, ha, hb, hedge⟩ := pathGraph_walk_crosses_index w.reverse v.val le_rfl (by omega)
    have hav : a = v := Fin.ext ha
    have hbu : b = u := Fin.ext (hb.trans hbackward)
    simpa [hav, hbu, Sym2.eq_swap] using hedge

theorem centerPath_isTree (k : ℕ) : (pathGraph (2 * k + 2)).IsTree := by
  refine ⟨?_, pathGraph_acyclic _⟩
  convert pathGraph_connected (2 * k + 1) using 1

theorem edge_le_walkBottleneck {V : Type*} {G : SimpleGraph V} (price : V → ℝ)
    {s t x y : V} (w : G.Walk s t) (hedge : s(x, y) ∈ w.edges) :
    min (price x) (price y) ≤ walkBottleneck price w := by
  induction w with
  | nil => simp at hedge
  | @cons s u t edge w ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hedge
    rcases hedge with heq | hedge
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_max_left _ _
      · simpa only [walkBottleneck, min_comm] using
          (le_max_left (min (price y) (price x)) (walkBottleneck price w))
    · exact (ih hedge).trans (le_max_right _ _)

theorem cut_price_le_walkBottleneck {n : ℕ} (price : Fin n → ℝ)
    {a b : Fin n} (w : (pathGraph n).Walk a b) {k : ℕ}
    (ha : a.val ≤ k) (hb : k < b.val) {c : ℝ}
    (hprice : ∀ u v : Fin n, u.val = k → v.val = k + 1 → c ≤ min (price u) (price v)) :
    c ≤ walkBottleneck price w := by
  obtain ⟨u, v, hu, hv, hedge⟩ := pathGraph_walk_crosses_index w k ha hb
  exact (hprice u v hu hv).trans (edge_le_walkBottleneck price w hedge)

theorem cut_price_le_walkBottleneck_reverse {n : ℕ} (price : Fin n → ℝ)
    {a b : Fin n} (w : (pathGraph n).Walk a b) {k : ℕ}
    (ha : k < a.val) (hb : b.val ≤ k) {c : ℝ}
    (hprice : ∀ u v : Fin n, u.val = k → v.val = k + 1 → c ≤ min (price u) (price v)) :
    c ≤ walkBottleneck price w := by
  obtain ⟨u, v, hu, hv, hedge⟩ := pathGraph_walk_crosses_index w.reverse k hb ha
  have hedge' : s(u, v) ∈ w.edges := by simpa using hedge
  exact (hprice u v hu hv).trans (edge_le_walkBottleneck price w hedge')

def positionPrice (base : ℝ) (k : ℕ) (x : Fin (2 * k + 2)) : ℝ :=
  10 * buyingLevel base (positionOccurrence x).2.val

theorem positionPrice_left (base : ℝ) (k : ℕ) (x : Fin (2 * k + 2)) (hx : x.val ≤ k) :
    positionPrice base k x = 10 * buyingLevel base x.val := by
  simp [positionPrice, positionOccurrence, hx]

theorem positionPrice_right (base : ℝ) (k : ℕ) (x : Fin (2 * k + 2)) (hx : k < x.val) :
    positionPrice base k x = 10 * buyingLevel base (2 * k + 1 - x.val) := by
  simp [positionPrice, positionOccurrence, not_le_of_gt hx]

theorem left_same_side_bottleneck {base : ℝ} (hbase : 0 ≤ base) {k : ℕ}
    (j j' : Fin (k + 1)) (hjj' : j.val < j'.val)
    (w : (pathGraph (2 * k + 2)).Walk
      (occurrencePosition (false, j)) (occurrencePosition (false, j'))) :
    10 * buyingLevel base (j'.val - 1) ≤ walkBottleneck (positionPrice base k) w := by
  have hj := j.isLt
  have hj' := j'.isLt
  apply cut_price_le_walkBottleneck (positionPrice base k) w
    (k := j'.val - 1) (by change j.val ≤ j'.val - 1; omega)
    (by change j'.val - 1 < j'.val; omega)
  intro u v hu hv
  rw [positionPrice_left base k u (by omega), positionPrice_left base k v (by omega), hu, hv]
  apply le_min le_rfl
  exact mul_le_mul_of_nonneg_left (buyingLevel_mono hbase (by omega)) (by norm_num)

theorem left_same_side_bottleneck_reverse {base : ℝ} (hbase : 0 ≤ base) {k : ℕ}
    (j j' : Fin (k + 1)) (hjj' : j.val < j'.val)
    (w : (pathGraph (2 * k + 2)).Walk
      (occurrencePosition (false, j')) (occurrencePosition (false, j))) :
    10 * buyingLevel base (j'.val - 1) ≤ walkBottleneck (positionPrice base k) w := by
  have hj := j.isLt
  have hj' := j'.isLt
  apply cut_price_le_walkBottleneck_reverse (positionPrice base k) w
    (k := j'.val - 1) (by change j'.val - 1 < j'.val; omega)
    (by change j.val ≤ j'.val - 1; omega)
  intro u v hu hv
  rw [positionPrice_left base k u (by omega), positionPrice_left base k v (by omega), hu, hv]
  apply le_min le_rfl
  exact mul_le_mul_of_nonneg_left (buyingLevel_mono hbase (by omega)) (by norm_num)

theorem right_same_side_bottleneck {base : ℝ} (hbase : 0 ≤ base) {k : ℕ}
    (j j' : Fin (k + 1)) (hjj' : j.val < j'.val)
    (w : (pathGraph (2 * k + 2)).Walk
      (occurrencePosition (true, j)) (occurrencePosition (true, j'))) :
    10 * buyingLevel base (j'.val - 1) ≤ walkBottleneck (positionPrice base k) w := by
  have hj := j.isLt
  have hj' := j'.isLt
  apply cut_price_le_walkBottleneck_reverse (positionPrice base k) w
    (k := 2 * k + 1 - j'.val)
    (by change 2 * k + 1 - j'.val < 2 * k + 1 - j.val; omega)
    (by change 2 * k + 1 - j'.val ≤ 2 * k + 1 - j'.val; rfl)
  intro u v hu hv
  rw [positionPrice_right base k u (by omega), positionPrice_right base k v (by omega), hu, hv]
  have hleft : 2 * k + 1 - (2 * k + 1 - j'.val) = j'.val := by omega
  have hright : 2 * k + 1 - (2 * k + 1 - j'.val + 1) = j'.val - 1 := by omega
  rw [hleft, hright]
  apply le_min _ le_rfl
  exact mul_le_mul_of_nonneg_left (buyingLevel_mono hbase (by omega)) (by norm_num)

theorem right_same_side_bottleneck_reverse {base : ℝ} (hbase : 0 ≤ base) {k : ℕ}
    (j j' : Fin (k + 1)) (hjj' : j.val < j'.val)
    (w : (pathGraph (2 * k + 2)).Walk
      (occurrencePosition (true, j')) (occurrencePosition (true, j))) :
    10 * buyingLevel base (j'.val - 1) ≤ walkBottleneck (positionPrice base k) w := by
  have hj := j.isLt
  have hj' := j'.isLt
  apply cut_price_le_walkBottleneck (positionPrice base k) w
    (k := 2 * k + 1 - j'.val)
    (by change 2 * k + 1 - j'.val ≤ 2 * k + 1 - j'.val; rfl)
    (by change 2 * k + 1 - j'.val < 2 * k + 1 - j.val; omega)
  intro u v hu hv
  rw [positionPrice_right base k u (by omega), positionPrice_right base k v (by omega), hu, hv]
  have hleft : 2 * k + 1 - (2 * k + 1 - j'.val) = j'.val := by omega
  have hright : 2 * k + 1 - (2 * k + 1 - j'.val + 1) = j'.val - 1 := by omega
  rw [hleft, hright]
  apply le_min _ le_rfl
  exact mul_le_mul_of_nonneg_left (buyingLevel_mono hbase (by omega)) (by norm_num)

theorem across_bottleneck {base : ℝ} {k : ℕ} (j j' : Fin (k + 1))
    (w : (pathGraph (2 * k + 2)).Walk
      (occurrencePosition (false, j)) (occurrencePosition (true, j'))) :
    10 * buyingLevel base k ≤ walkBottleneck (positionPrice base k) w := by
  have hj := j.isLt
  have hj' := j'.isLt
  apply cut_price_le_walkBottleneck (positionPrice base k) w (k := k)
    (by change j.val ≤ k; omega) (by change k < 2 * k + 1 - j'.val; omega)
  intro u v hu hv
  rw [positionPrice_left base k u (by omega), positionPrice_right base k v (by omega), hu, hv]
  have heq : 2 * k + 1 - (k + 1) = k := by omega
  simp [heq]

theorem across_bottleneck_reverse {base : ℝ} {k : ℕ} (j j' : Fin (k + 1))
    (w : (pathGraph (2 * k + 2)).Walk
      (occurrencePosition (true, j')) (occurrencePosition (false, j))) :
    10 * buyingLevel base k ≤ walkBottleneck (positionPrice base k) w := by
  have hj := j.isLt
  have hj' := j'.isLt
  apply cut_price_le_walkBottleneck_reverse (positionPrice base k) w (k := k)
    (by change k < 2 * k + 1 - j'.val; omega) (by change j.val ≤ k; omega)
  intro u v hu hv
  rw [positionPrice_left base k u (by omega), positionPrice_right base k v (by omega), hu, hv]
  have heq : 2 * k + 1 - (k + 1) = k := by omega
  simp [heq]

end BuyAtBulkTight.Rounding
