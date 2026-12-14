import BuyAtBulkTight.Rounding.GeometricGrid

/-! Finite logarithmic averaging over geometric-grid shifts. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators

namespace FinitePartition
variable {a b : ℝ} (T : FinitePartition a b)

def logWidth (j : Fin T.count) : ℝ := Real.log (T.right j) - Real.log (T.left j)

theorem logWidth_nonneg (ha : 0 < a) (j : Fin T.count) : 0 ≤ T.logWidth j := by
  exact sub_nonneg.mpr (Real.log_le_log
    (ha.trans_le (T.point_bounds j.val j.isLt.le).1)
    (T.increasing _ _ (Nat.lt_succ_self _) j.isLt).le)

theorem sum_logWidth : (∑ j, T.logWidth j) = Real.log b - Real.log a := by
  change (∑ j : Fin T.count, (Real.log (T.point (j.val + 1)) - Real.log (T.point j.val))) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.log (T.point (j + 1)) - Real.log (T.point j)),
    sum_adjacent (fun j => Real.log (T.point j)), T.first, T.last]

theorem left_logWidth_le (ha : 0 < a) (j : Fin T.count) :
    T.left j * T.logWidth j ≤ T.width j := by
  have hl : 0 < T.left j := ha.trans_le (T.point_bounds j.val j.isLt.le).1
  have hr : 0 < T.right j := hl.trans (T.increasing _ _ (Nat.lt_succ_self _) j.isLt)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr hl)
  rw [Real.log_div hr.ne' hl.ne'] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hl.le
  have hdiv : T.left j * (T.right j / T.left j) = T.right j := by field_simp
  unfold logWidth width
  nlinarith

theorem prefix_width (threshold : ℝ) (hlo : a ≤ threshold) (hhi : threshold ≤ b)
    (hno : ∀ j : Fin T.count, ¬ (T.left j < threshold ∧ threshold < T.right j)) :
    (∑ j, if T.left j < threshold then T.width j else 0) = threshold - a := by
  classical
  calc
    _ = ∑ j, (min threshold (T.right j) - min threshold (T.left j)) := by
      apply Finset.sum_congr rfl
      intro j _
      have hlr : T.left j ≤ T.right j := (T.increasing _ _ (Nat.lt_succ_self _) j.isLt).le
      by_cases hj : T.left j < threshold
      · have hr : T.right j ≤ threshold := by
          by_contra hn
          exact hno j ⟨hj, lt_of_not_ge hn⟩
        simp only [ite_eq_left hj, min_eq_right hr, min_eq_right hj.le]
        rfl
      · have hl : threshold ≤ T.left j := le_of_not_gt hj
        simp only [ite_eq_right hj, min_eq_left hl, min_eq_left (hl.trans hlr), sub_self]
    _ = min threshold b - min threshold a := by
      change (∑ j : Fin T.count,
        (min threshold (T.point (j.val + 1)) - min threshold (T.point j.val))) = _
      rw [Fin.sum_univ_eq_sum_range (fun j => min threshold (T.point (j + 1)) - min threshold (T.point j)),
        sum_adjacent (fun j => min threshold (T.point j)), T.first, T.last]
    _ = _ := by rw [min_eq_left hhi, min_eq_right hlo]

end FinitePartition

namespace PositiveScale
variable {U : ℝ} (S : PositiveScale U)

/-- A finite sum gives the exact coefficient `5` before normalization by
`log 6`; the shift is evaluated at every interval's left endpoint. -/
theorem finite_shift_sum (T : FinitePartition 1 6)
    (hno : ∀ j : Fin T.count, ¬ (T.left j < S.threshold ∧ S.threshold < T.right j)) :
    (∑ j, T.logWidth j * S.round (T.left j)) ≤ 5 * U := by
  have hprefix := T.prefix_width S.threshold S.threshold_bounds.1 S.threshold_bounds.2.le hno
  have hwidth := T.sum_width
  calc
    _ ≤ ∑ j, (if T.left j < S.threshold then 6 * S.base else S.base) * T.width j := by
      apply Finset.sum_le_sum
      intro j _
      have hw := T.left_logWidth_le (by norm_num) j
      by_cases hj : T.left j < S.threshold
      · have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ 6 * S.base from by have := S.base_pos; positivity)
        simp only [round, ite_eq_left hj]
        nlinarith
      · have hm := mul_le_mul_of_nonneg_left hw S.base_pos.le
        simp only [round, ite_eq_right hj]
        nlinarith
    _ = S.base * (∑ j, T.width j) + 5 * S.base *
        (∑ j, if T.left j < S.threshold then T.width j else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = 5 * U := by rw [hprefix, hwidth]; nlinarith [S.value_eq]

end PositiveScale

def gridThreshold (U : ℝ) : ℝ :=
  if hU : 0 < U then (choosePositiveScale U hU).threshold else 1

theorem gridThreshold_bounds (U : ℝ) : 1 ≤ gridThreshold U ∧ gridThreshold U < 6 := by
  unfold gridThreshold
  split_ifs with hU
  · exact (choosePositiveScale U hU).threshold_bounds
  · norm_num

theorem exists_shiftPartition {I : Type*} [Fintype I] (U : I → ℝ) :
    ∃ T : FinitePartition 1 6, ∀ i, ∀ j : Fin T.count,
      ¬ (T.left j < gridThreshold (U i) ∧ gridThreshold (U i) < T.right j) := by
  classical
  let S : Finset ℝ := insert 1 (insert 6 (Finset.univ.image (fun i => gridThreshold (U i))))
  have h1 : (1 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have h6 : (6 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hb : ∀ x ∈ S, (1 : ℝ) ≤ x ∧ x ≤ 6 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(gridThreshold_bounds _).1, (gridThreshold_bounds _).2.le⟩
  obtain ⟨T, hT⟩ := exists_partition_of_finset S h1 h6 hb
  refine ⟨T, ?_⟩
  intro i j
  have hi : gridThreshold (U i) ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  obtain ⟨k, hk, heq⟩ := hT _ hi
  simpa only [heq] using T.no_point_between j k hk

theorem gridRound_finite_shift_sum (U : ℝ) (hU : 0 ≤ U) (T : FinitePartition 1 6)
    (hno : ∀ j : Fin T.count, ¬ (T.left j < gridThreshold U ∧ gridThreshold U < T.right j)) :
    (∑ j, T.logWidth j * gridRound U (T.left j)) ≤ 5 * U := by
  by_cases hpos : 0 < U
  · simp only [gridRound, dite_eq_left hpos]
    apply (choosePositiveScale U hpos).finite_shift_sum T
    simpa only [gridThreshold, dite_eq_left hpos] using hno
  · have hz : U = 0 := le_antisymm (le_of_not_gt hpos) hU
    simp [hz]

/-- The minimizing candidate is an actual left endpoint of a finite
partition. Positive rounded labels belong to one common geometric grid. -/
theorem exists_good_shift {I : Type*} [Fintype I] (U weight : I → ℝ)
    (hU : ∀ i, 0 ≤ U i) (hw : ∀ i, 0 ≤ weight i) :
    ∃ shift : ℝ, 1 ≤ shift ∧ shift < 6 ∧
      (∑ i, weight i * gridRound (U i) shift) ≤ (45 / 16 : ℝ) * ∑ i, weight i * U i := by
  classical
  obtain ⟨T, hno⟩ := exists_shiftPartition U
  let cost : Fin T.count → ℝ := fun j => ∑ i, weight i * gridRound (U i) (T.left j)
  have htotal : (∑ j, T.logWidth j * cost j) ≤ 5 * ∑ i, weight i * U i := by
    dsimp [cost]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_left (gridRound_finite_shift_sum (U i) (hU i) T (hno i)) (hw i)
    convert hi using 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  have hne : (Finset.univ : Finset (Fin T.count)).Nonempty :=
    ⟨⟨0, T.count_pos (by norm_num)⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ cost hne
  refine ⟨T.left j, (T.point_bounds j.val j.isLt.le).1, ?_, ?_⟩
  · have hj := T.increasing j.val T.count j.isLt le_rfl
    simpa only [FinitePartition.left, T.last] using hj
  · have hsum : (∑ k, T.logWidth k) = Real.log 6 := by simpa using T.sum_logWidth
    have hminsum : cost j * Real.log 6 ≤ 5 * ∑ i, weight i * U i := by
      calc
        cost j * Real.log 6 = ∑ k, T.logWidth k * cost j := by
          rw [← hsum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ ≤ ∑ k, T.logWidth k * cost k := Finset.sum_le_sum
          (fun k hk => mul_le_mul_of_nonneg_left (hmin k hk) (T.logWidth_nonneg (by norm_num) k))
        _ ≤ _ := htotal
    have hdiv := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 6))).mpr hminsum
    have hnonneg : 0 ≤ ∑ i, weight i * U i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hU i))
    have hmean := mul_le_mul_of_nonneg_right mean_shift_coefficient_le
      hnonneg
    change cost j ≤ _
    apply hdiv.trans
    convert hmean using 1
    ring

end BuyAtBulkTight.Rounding
