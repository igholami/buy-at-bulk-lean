import BuyAtBulkTight.Packing.FractionalPrefixes
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Pairwise

/-!
# The chronological center scan and its capped-price packing bound

Rows are supplied in their processing order.  At one level a center is born
exactly when the opening mass of its overlap with earlier marks is small.
The final theorem derives its packing bound from retained path flows and
opening constraints, rather than assuming a packing certificate.
-/

namespace BuyAtBulkTight.Packing

open scoped BigOperators

variable {V R P : Type*} [Fintype V] [DecidableEq V]

noncomputable def selectCenters (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ) :
    List R → Finset V → List R
  | [], _ => []
  | r :: rows, seen =>
    if (∑ v ∈ marked r ∩ seen, opening v) < δ then
      r :: selectCenters marked opening δ rows (seen ∪ marked r)
    else selectCenters marked opening δ rows seen

/-- The overlaps are fixed at the instant a row is processed. -/
noncomputable def savedOverlaps (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ) :
    List R → Finset V → List (R × Finset V)
  | [], _ => []
  | r :: rows, seen =>
    if (∑ v ∈ marked r ∩ seen, opening v) < δ then
      savedOverlaps marked opening δ rows (seen ∪ marked r)
    else (r, marked r ∩ seen) :: savedOverlaps marked opening δ rows seen

omit [Fintype V] in
theorem savedOverlap_mass (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ)
    (rows : List R) (seen : Finset V) {q : R × Finset V}
    (hq : q ∈ savedOverlaps marked opening δ rows seen) :
    δ ≤ ∑ v ∈ q.2, opening v := by
  induction rows generalizing seen with
  | nil => simp [savedOverlaps] at hq
  | cons r rows ih =>
    by_cases h : (∑ v ∈ marked r ∩ seen, opening v) < δ
    · simp only [savedOverlaps, ite_eq_left h] at hq
      exact ih _ hq
    · simp only [savedOverlaps, ite_eq_right h, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact le_of_not_gt h
      · exact ih _ hq

omit [Fintype V] in
theorem savedOverlap_subset_marks (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ)
    (rows : List R) (seen : Finset V) {q : R × Finset V}
    (hq : q ∈ savedOverlaps marked opening δ rows seen) : q.2 ⊆ marked q.1 := by
  induction rows generalizing seen with
  | nil => simp [savedOverlaps] at hq
  | cons r rows ih =>
    by_cases h : (∑ v ∈ marked r ∩ seen, opening v) < δ
    · simp only [savedOverlaps, ite_eq_left h] at hq
      exact ih _ hq
    · simp only [savedOverlaps, ite_eq_right h, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Finset.inter_subset_left
      · exact ih _ hq

omit [Fintype V] in
theorem savedOverlap_nonempty (marked : R → Finset V) (opening : V → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (rows : List R) (seen : Finset V) {q : R × Finset V}
    (hq : q ∈ savedOverlaps marked opening δ rows seen) : q.2.Nonempty := by
  have hm := savedOverlap_mass marked opening δ rows seen hq
  by_contra hn
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hm
  exact (not_le_of_gt hδ) hm

omit [Fintype V] in
theorem savedOverlap_row_mem (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ)
    (rows : List R) (seen : Finset V) {q : R × Finset V}
    (hq : q ∈ savedOverlaps marked opening δ rows seen) : q.1 ∈ rows := by
  induction rows generalizing seen with
  | nil => simp [savedOverlaps] at hq
  | cons r rows ih =>
    by_cases h : (∑ v ∈ marked r ∩ seen, opening v) < δ
    · simp only [savedOverlaps, ite_eq_left h] at hq
      exact List.mem_cons_of_mem _ (ih _ hq)
    · simp only [savedOverlaps, ite_eq_right h, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ hq)

omit [Fintype V] in
theorem scan_lengths (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ)
    (rows : List R) (seen : Finset V) :
    (selectCenters marked opening δ rows seen).length +
      (savedOverlaps marked opening δ rows seen).length = rows.length := by
  induction rows generalizing seen with
  | nil => simp [selectCenters, savedOverlaps]
  | cons r rows ih =>
    by_cases h : (∑ v ∈ marked r ∩ seen, opening v) < δ
    · simp only [selectCenters, savedOverlaps, ite_eq_left h, List.length_cons]
      have hi := ih (seen ∪ marked r)
      omega
    · simp only [selectCenters, savedOverlaps, ite_eq_right h, List.length_cons]
      have hi := ih seen
      omega

omit [Fintype V] in
theorem savedOverlaps_length_le (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ)
    (rows : List R) (seen : Finset V) :
    (savedOverlaps marked opening δ rows seen).length ≤ rows.length := by
  have h := scan_lengths marked opening δ rows seen
  omega

omit [Fintype V] in
theorem center_mem_rows (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ)
    (rows : List R) (seen : Finset V) {r : R}
    (hr : r ∈ selectCenters marked opening δ rows seen) : r ∈ rows := by
  induction rows generalizing seen with
  | nil => simp [selectCenters] at hr
  | cons q rows ih =>
    by_cases h : (∑ v ∈ marked q ∩ seen, opening v) < δ
    · simp only [selectCenters, ite_eq_left h, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ hr)
    · simp only [selectCenters, ite_eq_right h] at hr
      exact List.mem_cons_of_mem _ (ih _ hr)

omit [Fintype V] in
/-- Every processed row either creates a center or has its own saved
overlap.  This is a property of the executed scan, not an extra covering
assumption. -/
theorem row_center_or_saved (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ)
    (rows : List R) (seen : Finset V) {r : R} (hr : r ∈ rows) :
    r ∈ selectCenters marked opening δ rows seen ∨
      ∃ A, (r, A) ∈ savedOverlaps marked opening δ rows seen := by
  induction rows generalizing seen with
  | nil => simp at hr
  | cons q rows ih =>
    by_cases h : (∑ v ∈ marked q ∩ seen, opening v) < δ
    · simp only [selectCenters, savedOverlaps, ite_eq_left h]
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl List.mem_cons_self
      · rcases ih (seen ∪ marked q) hr with hc | hs
        · exact Or.inl (List.mem_cons_of_mem _ hc)
        · exact Or.inr hs
    · simp only [selectCenters, savedOverlaps, ite_eq_right h]
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr ⟨marked r ∩ seen, List.mem_cons_self⟩
      · rcases ih seen hr with hc | ⟨A, hA⟩
        · exact Or.inl hc
        · exact Or.inr ⟨A, List.mem_cons_of_mem _ hA⟩

omit [Fintype V] in
theorem centers_nodup (marked : R → Finset V) (opening : V → ℝ) (δ : ℝ)
    (rows : List R) (seen : Finset V) (hrows : rows.Nodup) :
    (selectCenters marked opening δ rows seen).Nodup := by
  induction rows generalizing seen with
  | nil => simp [selectCenters]
  | cons r rows ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hrows
    by_cases h : (∑ v ∈ marked r ∩ seen, opening v) < δ
    · simp only [selectCenters, ite_eq_left h]
      exact List.nodup_cons.mpr ⟨fun hr => hnot (center_mem_rows marked opening δ
        rows (seen ∪ marked r) hr), ih _ htail⟩
    · simpa only [selectCenters, ite_eq_right h] using ih seen htail

omit [Fintype V] in
/-- Each saved mark is either already present in the initial state or is
marked by a selected center with no larger length allowance. -/
theorem savedOverlap_owner (marked : R → Finset V) (opening : V → ℝ)
    (δ : ℝ) (rowAllowance : R → ℝ) (rows : List R)
    (sorted : rows.Pairwise (fun r s => rowAllowance r ≤ rowAllowance s))
    (seen : Finset V) {q : R × Finset V}
    (hq : q ∈ savedOverlaps marked opening δ rows seen) {v : V} (hv : v ∈ q.2) :
    v ∈ seen ∨ ∃ c ∈ selectCenters marked opening δ rows seen,
      v ∈ marked c ∧ rowAllowance c ≤ rowAllowance q.1 := by
  induction rows generalizing seen with
  | nil => simp [savedOverlaps] at hq
  | cons r rows ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp sorted
    by_cases h : (∑ w ∈ marked r ∩ seen, opening w) < δ
    · simp only [savedOverlaps, ite_eq_left h] at hq
      rcases ih htail (seen ∪ marked r) hq with hvseen | ⟨c, hc, hvc, hallow⟩
      · rcases Finset.mem_union.mp hvseen with hvold | hvnew
        · exact Or.inl hvold
        · apply Or.inr
          refine ⟨r, ?_, hvnew, ?_⟩
          · simp [selectCenters, h]
          · exact hhead _ (savedOverlap_row_mem marked opening δ rows (seen ∪ marked r) hq)
      · apply Or.inr
        refine ⟨c, ?_, hvc, hallow⟩
        simpa only [selectCenters, ite_eq_left h, List.mem_cons] using Or.inr hc
    · simp only [savedOverlaps, ite_eq_right h, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inl (Finset.mem_inter.mp hv).2
      · simpa only [selectCenters, ite_eq_right h] using ih htail seen hq

noncomputable def budgetLeft (weight : V → ℝ) (seen : Finset V) : ℝ :=
  ∑ v, if v ∈ seen then 0 else weight v

theorem budgetLeft_nonneg (weight : V → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (seen : Finset V) : 0 ≤ budgetLeft weight seen := by
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · exact le_rfl
  · exact hw v

theorem fresh_budget_partition (weight : V → ℝ) (seen marked : Finset V) :
    (∑ v ∈ marked \ seen, weight v) + budgetLeft weight (seen ∪ marked) =
      budgetLeft weight seen := by
  classical
  have hset : marked \ seen =
      (Finset.univ : Finset V).filter (fun v => v ∈ marked ∧ v ∉ seen) := by
    ext v
    simp
  rw [hset, Finset.sum_filter]
  unfold budgetLeft
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hs : v ∈ seen <;> by_cases hm : v ∈ marked <;> simp [hs, hm]

private theorem count_bound_of_fresh_charge (marked : R → Finset V)
    (opening weight : V → ℝ) (δ a : ℝ) (hw : ∀ v, 0 ≤ weight v)
    (hstep : ∀ r seen, (∑ v ∈ marked r ∩ seen, opening v) < δ →
      a ≤ ∑ v ∈ marked r \ seen, weight v)
    (rows : List R) (seen : Finset V) :
    a * (selectCenters marked opening δ rows seen).length ≤ budgetLeft weight seen := by
  induction rows generalizing seen with
  | nil => simpa [selectCenters] using budgetLeft_nonneg weight hw seen
  | cons r rows ih =>
    by_cases h : (∑ v ∈ marked r ∩ seen, opening v) < δ
    · have hs := hstep r seen h
      have ht := ih (seen ∪ marked r)
      have hb := fresh_budget_partition weight seen (marked r)
      simp only [selectCenters, ite_eq_left h, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
    · simpa only [selectCenters, ite_eq_right h] using ih seen

/-- The first inequality in the manuscript's center-packing lemma, at one
buying level.  The center list is constructed by the actual threshold test. -/
theorem center_packing {PathIndex : R → Type*}
    (paths : (r : R) → Finset (PathIndex r)) (path : (r : R) → PathIndex r → List V)
    (flow : (r : R) → PathIndex r → ℝ) (buying opening : V → ℝ) (τ ρ : ℝ)
    (hf : ∀ r p, 0 ≤ flow r p) (hb : ∀ v, 0 ≤ buying v)
    (hx : ∀ v, 0 ≤ opening v) (hτ : 0 < τ) (hρ : 0 < ρ)
    (hnodup : ∀ r p, p ∈ paths r → (path r p).Nodup)
    (hfull : ∀ r p, p ∈ paths r → τ ≤ listCost buying (path r p))
    (hmass : ∀ r, ρ ≤ ∑ p ∈ paths r, flow r p)
    (hload : ∀ r v, resourceLoad (paths r) (flow r)
      (fun p => (path r p).toFinset) v ≤ opening v)
    (rows : List R) :
    ((selectCenters (fun r => marks (paths r) (path r) buying τ)
      opening (ρ / 21) rows ∅).length : ℝ) * τ ≤
      (21 / (20 * ρ)) * ∑ v, min (buying v) τ * opening v := by
  classical
  let marked := fun r => marks (paths r) (path r) buying τ
  let weight := fun v => min (buying v) τ * opening v
  have hw : ∀ v, 0 ≤ weight v := fun v => mul_nonneg (le_min (hb v) hτ.le) (hx v)
  have hstep : ∀ r seen, (∑ v ∈ marked r ∩ seen, opening v) < ρ / 21 →
      (ρ - ρ / 21) * τ ≤ ∑ v ∈ marked r \ seen, weight v := by
    intro r seen hsmall
    have hfresh := fresh_charge_lower (paths r) (path r) (flow r) buying opening
      τ ρ (ρ / 21) (marked r ∩ seen) (hf r) hb hτ (hnodup r) (hfull r)
      (hmass r) (hload r) hsmall
    have hset : marked r \ (marked r ∩ seen) = marked r \ seen := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · intro h
        exact ⟨h.1, fun hs => h.2 ⟨h.1, hs⟩⟩
      · intro h
        exact ⟨h.1, fun hs => h.2 hs.2⟩
    change (ρ - ρ / 21) * τ < ∑ v ∈ marked r \ (marked r ∩ seen), weight v at hfresh
    rw [hset] at hfresh
    exact hfresh.le
  have hcount := count_bound_of_fresh_charge marked opening weight (ρ / 21)
    ((ρ - ρ / 21) * τ) hw hstep rows ∅
  simp [budgetLeft] at hcount
  have hden : 0 < 20 * ρ := by positivity
  have hdiv : ((selectCenters marked opening (ρ / 21) rows ∅).length : ℝ) * τ ≤
      (21 * ∑ v, weight v) / (20 * ρ) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  convert hdiv using 1
  dsimp [marked, weight]
  ring

omit [DecidableEq V] in
theorem capped_buying_le_buying (buying opening : V → ℝ) (τ : ℝ)
    (hx : ∀ v, 0 ≤ opening v) :
    (∑ v, min (buying v) τ * opening v) ≤ ∑ v, buying v * opening v := by
  apply Finset.sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hx v)

end BuyAtBulkTight.Packing
