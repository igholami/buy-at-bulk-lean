import BuyAtBulkTight.WordRam.PeriodicShiftSum

/-! An actual rational candidate among at most five events per positive label,
with the weighted `45/16` bound proved by finite logarithmic averaging. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators
open BuyAtBulkTight.Rounding

def shiftCandidates {I : Type} [Fintype I] (U : I → ℚ) : Finset ℚ :=
  insert 1 (Finset.univ.image (fun x : I × Fin 5 => averagingEvent (U x.1) x.2))

theorem shiftCandidates_one {I : Type} [Fintype I] (U : I → ℚ) : 1 ∈ shiftCandidates U :=
  Finset.mem_insert_self _ _

theorem shiftCandidates_event {I : Type} [Fintype I] (U : I → ℚ) (i : I) (s : Fin 5) :
    averagingEvent (U i) s ∈ shiftCandidates U :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, s), Finset.mem_univ _, rfl⟩)

theorem shiftCandidates_bounds {I : Type} [Fintype I] (U : I → ℚ) (shift : ℚ)
    (member : shift ∈ shiftCandidates U) : 1 ≤ shift ∧ shift < 8192 := by
  rcases Finset.mem_insert.mp member with rfl | member
  · norm_num
  · obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp member
    exact averagingEvent_bounds (U i) s

theorem shiftCandidates_card {I : Type} [Fintype I] (U : I → ℚ) :
    (shiftCandidates U).card ≤ 5 * Fintype.card I + 1 := by
  calc
    _ ≤ (Finset.univ.image (fun x : I × Fin 5 => averagingEvent (U x.1) x.2)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (I × Fin 5)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = _ := by simp [Nat.mul_comm]

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem exists_partition_with_membership (S : Finset ℝ) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hbounded : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    ∃ T : FinitePartition a b, (∀ x ∈ S, ∃ k ≤ T.count, T.point k = x) ∧
      (∀ k ≤ T.count, T.point k ∈ S) ∧ T.count + 1 = S.card := by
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
  refine ⟨⟨n, point, ?_, hfirst, hlast⟩, ?_, ?_, ?_⟩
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

  · intro k _
    exact S.orderEmbOfFin_mem hlen _
  · exact hlen.symm

theorem exists_periodic_partition {I : Type} [Fintype I] (U : I → ℚ) :
    ∃ T : FinitePartition 1 8192,
      (∀ i s j, ¬ (T.left j < (averagingEvent (U i) s : ℝ) ∧
        (averagingEvent (U i) s : ℝ) < T.right j)) ∧
      (∀ j, ∃ shift ∈ shiftCandidates U, (shift : ℝ) = T.left j) ∧
      T.count ≤ 5 * Fintype.card I + 1 := by
  classical
  let C := shiftCandidates U
  let S : Finset ℝ := (insert 8192 C).image (fun q : ℚ => (q : ℝ))
  have first : (1 : ℝ) ∈ S := Finset.mem_image.mpr
    ⟨1, Finset.mem_insert_of_mem (shiftCandidates_one U), by norm_num⟩
  have last : (8192 : ℝ) ∈ S := Finset.mem_image.mpr
    ⟨8192, Finset.mem_insert_self _ _, by norm_num⟩
  have bounded : ∀ x ∈ S, (1 : ℝ) ≤ x ∧ x ≤ 8192 := by
    intro x member
    change x ∈ (insert (8192 : ℚ) C).image (fun q : ℚ => (q : ℝ)) at member
    obtain ⟨q, belongs, rfl⟩ := Finset.mem_image.mp member
    rcases Finset.mem_insert.mp belongs with rfl | belongs
    · norm_num
    · have bounds := shiftCandidates_bounds U q belongs
      exact_mod_cast (show 1 ≤ q ∧ q ≤ 8192 from ⟨bounds.1, bounds.2.le⟩)
  obtain ⟨T, covers, points, count⟩ := exists_partition_with_membership S first last bounded
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i s j
    have member : (averagingEvent (U i) s : ℝ) ∈ S := Finset.mem_image.mpr
      ⟨averagingEvent (U i) s, Finset.mem_insert_of_mem (shiftCandidates_event U i s), rfl⟩
    obtain ⟨k, bound, equal⟩ := covers _ member
    simpa only [equal] using T.no_point_between j k bound
  · intro j
    have member : T.left j ∈ S := points j.val j.isLt.le
    obtain ⟨q, member, equal⟩ := Finset.mem_image.mp member
    have before : T.left j < 8192 := by
      simpa only [FinitePartition.left, T.last] using T.increasing j.val T.count j.isLt le_rfl
    rcases Finset.mem_insert.mp member with endpoint | member
    · have endpoint' : T.left j = 8192 := by rw [← equal, endpoint]; norm_num
      exact False.elim ((ne_of_lt before) endpoint')
    · exact ⟨q, member, equal⟩
  · have imageBound : S.card ≤ (insert (8192 : ℚ) C).card := Finset.card_image_le
    have insertBound := Finset.card_insert_le (8192 : ℚ) C
    have candidates := shiftCandidates_card U
    change C.card ≤ 5 * Fintype.card I + 1 at candidates
    omega

/-- The selected value is one of the explicitly enumerable rational events;
the weights may be arbitrary nonnegative reals. -/
theorem exists_good_periodic_shift {I : Type} [Fintype I] (U : I → ℚ) (weight : I → ℝ)
    (nonnegative : ∀ i, 0 ≤ U i) (weights : ∀ i, 0 ≤ weight i) :
    ∃ shift ∈ shiftCandidates U, 1 ≤ shift ∧ shift < 8192 ∧
      (∑ i, weight i * (periodicRound (U i) shift : ℝ)) ≤
        (45 / 16 : ℝ) * ∑ i, weight i * (U i : ℝ) := by
  classical
  obtain ⟨T, noInterior, points, _⟩ := exists_periodic_partition U
  let cost : Fin T.count → ℝ := fun j => ∑ i, weight i * realPeriodicRound (U i) (T.left j)
  have total : (∑ j, T.logWidth j * cost j) ≤
      (4 * 5 + (512 / 81 : ℝ) - 1) * ∑ i, weight i * (U i : ℝ) := by
    dsimp [cost]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    have bound := mul_le_mul_of_nonneg_left
      (periodic_finite_shift_sum (U i) (nonnegative i) T (noInterior i)) (weights i)
    convert bound using 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  have nonempty : (Finset.univ : Finset (Fin T.count)).Nonempty :=
    ⟨⟨0, T.count_pos (by norm_num)⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, minimum⟩ := Finset.exists_min_image Finset.univ cost nonempty
  obtain ⟨shift, member, equal⟩ := points j
  have range := shiftCandidates_bounds U shift member
  have value : cost j = ∑ i, weight i * (periodicRound (U i) shift : ℝ) := by
    dsimp [cost]
    rw [← equal]
    apply Finset.sum_congr rfl
    intro i _
    rw [realPeriodicRound_rat (U i) shift (nonnegative i) range.1 range.2]
  refine ⟨shift, member, range.1, range.2, ?_⟩
  have sumLog : (∑ k, T.logWidth k) = Real.log 8192 := by simpa using T.sum_logWidth
  have minimumSum : cost j * Real.log 8192 ≤
      (4 * 5 + (512 / 81 : ℝ) - 1) * ∑ i, weight i * (U i : ℝ) := by
    calc
      _ = ∑ k, T.logWidth k * cost j := by
        rw [← sumLog, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ ∑ k, T.logWidth k * cost k := Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (minimum k hk) (T.logWidth_nonneg (by norm_num) k)
      _ ≤ _ := total
  have normalized := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 8192))).mpr minimumSum
  have logarithm : Real.log (8192 : ℝ) = 13 * Real.log 2 := by
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, Real.log_pow]
    norm_num
  have mean : (4 * 5 + (512 / 81 : ℝ) - 1) / Real.log 8192 ≤ 45 / 16 := by
    rw [logarithm]
    exact periodic_mean_coefficient_lt.le
  have nonnegativeSum : 0 ≤ ∑ i, weight i * (U i : ℝ) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (weights i) (by exact_mod_cast nonnegative i)
  rw [← value]
  apply normalized.trans
  convert mul_le_mul_of_nonneg_right mean nonnegativeSum using 1 <;> ring

#print axioms exists_good_periodic_shift
#print axioms shiftCandidates_card

end
end BuyAtBulkTight.WordRam
