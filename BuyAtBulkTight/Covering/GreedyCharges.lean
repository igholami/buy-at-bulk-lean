import BuyAtBulkTight.Covering.GreedyRun

/-! Dual fitting for the actual minimum-ratio greedy cover, with a common
threshold removed from every row charge. -/

noncomputable section
namespace BuyAtBulkTight.Covering

open scoped BigOperators

variable {V R : Type*} [DecidableEq V] [DecidableEq R]

namespace GreedyRun

variable {A : R → Finset V} {buying : V → ℝ}
    {U : Finset R} {chosen : List V} {charge : R → ℝ}

/-- The excess charges incident to one vertex are bounded by its truncated
harmonic sum.  This is derived from every greedy choice, not imposed as a
condition on the final charge vector. -/
theorem incident_excess_bound (run : GreedyRun A buying U chosen charge)
    (hb : ∀ v, 0 ≤ buying v) (t : ℝ) (v : V) :
    (∑ r ∈ incident A U v, excess (charge r) t) ≤
      truncatedSum (buying v) t (degree A U v) := by
  induction run with
  | done => simp [incident, degree]
  | step U u chosen charge hpos hmin tail ih =>
    by_cases hvzero : degree A U v = 0
    · have hempty : incident A U v = ∅ := Finset.card_eq_zero.mp hvzero
      simp [hempty, hvzero]
    · let I := incident A U v
      let D := incident A U u
      let removed := I ∩ D
      have hrest : I \ removed = incident A (U \ D) v := by
        rw [incident_sdiff]
        change I \ (I ∩ D) = I \ D
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · intro h
          exact ⟨h.1, fun hd => h.2 ⟨h.1, hd⟩⟩
        · intro h
          exact ⟨h.1, fun hd => h.2 hd.2⟩
      have hremoved : removed ⊆ I := Finset.inter_subset_left
      have hcard : removed.card = degree A U v - degree A (U \ D) v := by
        have heq := Finset.card_sdiff_add_card_eq_card hremoved
        rw [hrest] at heq
        dsimp only [degree, I] at heq ⊢
        omega
      have hdegree : degree A (U \ D) v ≤ degree A U v := by
        apply Finset.card_le_card
        rw [incident_sdiff]
        exact Finset.sdiff_subset
      have hcharge : ratio A buying U u ≤ buying v / degree A U v :=
        hmin v (Nat.pos_of_ne_zero hvzero)
      have hsum :
          (∑ r ∈ I, excess
            ((fun r => if r ∈ D then ratio A buying U u else charge r) r) t) =
          (removed.card : ℝ) * excess (ratio A buying U u) t +
            ∑ r ∈ incident A (U \ D) v, excess (charge r) t := by
        calc
          _ = ∑ r ∈ I, if r ∈ removed then excess (ratio A buying U u) t
                else excess (charge r) t := by
            apply Finset.sum_congr rfl
            intro r hr
            by_cases hd : r ∈ D <;> simp [removed, hr, hd]
          _ = (removed.card : ℝ) * excess (ratio A buying U u) t +
                ∑ r ∈ I \ removed, excess (charge r) t :=
            sum_piecewise_partition I removed hremoved _ _
          _ = _ := by rw [hrest]
      calc
        _ = (removed.card : ℝ) * excess (ratio A buying U u) t +
              ∑ r ∈ incident A (U \ D) v, excess (charge r) t := hsum
        _ ≤ (removed.card : ℝ) * excess (buying v / degree A U v) t +
              truncatedSum (buying v) t (degree A (U \ D) v) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (excess_mono hcharge t) (Nat.cast_nonneg _)) ih
        _ = ((degree A U v - degree A (U \ D) v : ℕ) : ℝ) *
              excess (buying v / degree A U v) t +
              truncatedSum (buying v) t (degree A (U \ D) v) := by rw [hcard]
        _ ≤ _ := block_charge_le (hb v) t hdegree

end GreedyRun

omit [DecidableEq R] in
theorem fractional_incidence_identity [Fintype V] (A : R → Finset V) (U : Finset R)
    (opening : V → ℝ) (charge : R → ℝ) :
    (∑ r ∈ U, (∑ v ∈ A r, opening v) * charge r) =
      ∑ v, opening v * ∑ r ∈ incident A U v, charge r := by
  classical
  have hexpand : ∀ r, (∑ v ∈ A r, opening v) =
      ∑ v, if v ∈ A r then opening v else 0 := by
    intro r
    have hs : A r = (Finset.univ : Finset V).filter (fun v => v ∈ A r) := by
      ext v
      simp
    conv_lhs => rw [hs, Finset.sum_filter]
  simp_rw [hexpand, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [incident, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro r _
  by_cases hv : v ∈ A r <;> simp [hv]

namespace GreedyRun

variable [Fintype V] {A : R → Finset V} {buying : V → ℝ}
    {U : Finset R} {chosen : List V} {charge : R → ℝ}

theorem fractional_excess_bound (run : GreedyRun A buying U chosen charge)
    (hb : ∀ v, 0 ≤ buying v) (opening : V → ℝ) (hx : ∀ v, 0 ≤ opening v)
    {α : ℝ} (hα : 0 < α) (hcover : ∀ r ∈ U, α ≤ ∑ v ∈ A r, opening v)
    (t : ℝ) :
    (∑ r ∈ U, excess (charge r) t) ≤
      (1 / α) * ∑ v, opening v * truncatedSum (buying v) t (degree A U v) := by
  have hscaled : α * (∑ r ∈ U, excess (charge r) t) ≤
      ∑ v, opening v * truncatedSum (buying v) t (degree A U v) := by
    calc
      _ = ∑ r ∈ U, α * excess (charge r) t := Finset.mul_sum ..
      _ ≤ ∑ r ∈ U, (∑ v ∈ A r, opening v) * excess (charge r) t := by
        apply Finset.sum_le_sum
        intro r hr
        exact mul_le_mul_of_nonneg_right (hcover r hr) (excess_nonneg _ _)
      _ = ∑ v, opening v * ∑ r ∈ incident A U v, excess (charge r) t :=
        fractional_incidence_identity A U opening (fun r => excess (charge r) t)
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (run.incident_excess_bound hb t v) (hx v)
  have hdiv := (le_div_iff₀ hα).mpr (show
      (∑ r ∈ U, excess (charge r) t) * α ≤
      ∑ v, opening v * truncatedSum (buying v) t (degree A U v) by
        simpa [mul_comm] using hscaled)
  simpa [div_eq_mul_inv, mul_comm] using hdiv

/-- Cost of the purchased set, with `t` paid once for each original row. -/
theorem buying_bound (run : GreedyRun A buying U chosen charge)
    (hb : ∀ v, 0 ≤ buying v) (opening : V → ℝ) (hx : ∀ v, 0 ≤ opening v)
    {α : ℝ} (hα : 0 < α) (hcover : ∀ r ∈ U, α ≤ ∑ v ∈ A r, opening v)
    (t : ℝ) :
    (∑ v ∈ chosen.toFinset, buying v) ≤
      (U.card : ℝ) * t +
        (1 / α) * ∑ v, opening v * truncatedSum (buying v) t (degree A U v) := by
  rw [← run.charge_sum_eq_buyingCost]
  calc
    (∑ r ∈ U, charge r) ≤ ∑ r ∈ U, (t + excess (charge r) t) :=
      Finset.sum_le_sum fun r _ => self_le_threshold_add_excess _ _
    _ = (U.card : ℝ) * t + ∑ r ∈ U, excess (charge r) t := by simp [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add le_rfl (run.fractional_excess_bound hb opening hx hα hcover t)

end GreedyRun

/-- A finite common cover exists with the truncated-charge guarantee,
constructed by minimum-ratio greedy choices. -/
theorem exists_greedy_cover_truncated [Fintype V] (A : R → Finset V) (U : Finset R)
    (buying opening : V → ℝ) (hb : ∀ v, 0 ≤ buying v) (hx : ∀ v, 0 ≤ opening v)
    {α : ℝ} (hα : 0 < α) (hcover : ∀ r ∈ U, α ≤ ∑ v ∈ A r, opening v)
    (t : ℝ) :
    ∃ S : Finset V, (∀ r ∈ U, (S ∩ A r).Nonempty) ∧
      (∑ v ∈ S, buying v) ≤ (U.card : ℝ) * t +
        (1 / α) * ∑ v, opening v * truncatedSum (buying v) t (degree A U v) := by
  have hnonempty : ∀ r ∈ U, (A r).Nonempty := by
    intro r hr
    by_contra hn
    have hzero := Finset.not_nonempty_iff_eq_empty.mp hn
    have hm := hcover r hr
    rw [hzero, Finset.sum_empty] at hm
    exact (not_le_of_gt hα) hm
  obtain ⟨chosen, charge, run⟩ := exists_greedyRun A buying U hnonempty
  refine ⟨chosen.toFinset, ?_, run.buying_bound hb opening hx hα hcover t⟩
  intro r hr
  obtain ⟨v, hv, hvr⟩ := run.covers hr
  exact ⟨v, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv, hvr⟩⟩

end BuyAtBulkTight.Covering
