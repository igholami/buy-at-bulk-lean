import BuyAtBulkTight.Tariff.Costs
import BuyAtBulkTight.Tariff.Layers

/-! Concave increments and the exact subset inequalities for the menu LP dual. -/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

/-- Moving a nonnegative increment to an earlier starting load can only
increase its cost under a concave tariff. -/
theorem concave_diminishing {D : ℝ} {C : ℝ → ℝ}
    (hC : ConcaveOn ℝ (Set.Icc 0 D) C) {a b d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (hD : b + d ≤ D) :
    C (b + d) - C b ≤ C (a + d) - C a := by
  by_cases hzero : b + d - a = 0
  · have d0 : d = 0 := by linarith
    simp [d0]
  · have hpos : 0 < b + d - a := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
    let lam := (b - a) / (b + d - a)
    let mu := d / (b + d - a)
    have l0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hab) hpos.le
    have m0 : 0 ≤ mu := div_nonneg hd hpos.le
    have total : lam + mu = 1 := by dsimp [lam, mu]; field_simp; ring
    have first : lam * a + mu * (b + d) = a + d := by dsimp [lam, mu]; field_simp; ring
    have second : mu * a + lam * (b + d) = b := by dsimp [lam, mu]; field_simp; ring
    have hfirst : lam * C a + mu * C (b + d) ≤ C (lam * a + mu * (b + d)) :=
      hC.2 ⟨ha, by linarith⟩ ⟨by linarith, hD⟩ l0 m0 total
    have hsecond : mu * C a + lam * C (b + d) ≤ C (mu * a + lam * (b + d)) :=
      hC.2 ⟨ha, by linarith⟩ ⟨by linarith, hD⟩ m0 l0 (by linarith)
    rw [first] at hfirst
    rw [second] at hsecond
    have combine : (lam * C a + mu * C (b + d)) + (mu * C a + lam * C (b + d)) =
        C a + C (b + d) := by
      calc
        _ = (lam + mu) * (C a + C (b + d)) := by ring
        _ = _ := by rw [total, one_mul]
    linarith

namespace ThroughputLayers

variable {h : ℕ} (L : ThroughputLayers h)

theorem demandPrefix_nonneg {k : ℕ} (hk : k ≤ h) : 0 ≤ demandPrefix L.demand k := by
  apply Finset.sum_nonneg
  intro i hi
  exact (L.demand_pos i ((Finset.mem_range.mp hi).trans_le hk)).le

theorem demandPrefix_le_total {k : ℕ} (hk : k ≤ h) :
    demandPrefix L.demand k ≤ demandPrefix L.demand h := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
  intro i hi _
  exact (L.demand_pos i (Finset.mem_range.mp hi)).le

def increment (C : ℝ → ℝ) (i : ℕ) : ℝ :=
  C (demandPrefix L.demand (i + 1)) - C (demandPrefix L.demand i)

theorem increment_nonneg {C : ℝ → ℝ}
    (mono : MonotoneOn C (Set.Icc 0 (demandPrefix L.demand h))) {i : ℕ} (hi : i < h) :
    0 ≤ L.increment C i := by
  apply sub_nonneg.mpr
  apply mono
  · exact ⟨L.demandPrefix_nonneg hi.le, L.demandPrefix_le_total hi.le⟩
  · exact ⟨L.demandPrefix_nonneg (Nat.succ_le_of_lt hi),
      L.demandPrefix_le_total (Nat.succ_le_of_lt hi)⟩
  · rw [demandPrefix_succ]
    linarith [L.demand_pos i hi]

theorem increment_prefix (C : ℝ → ℝ) (k : ℕ) :
    demandPrefix (L.increment C) k = C (demandPrefix L.demand k) - C 0 := by
  change (∑ i ∈ Finset.range k,
    (C (demandPrefix L.demand (i + 1)) - C (demandPrefix L.demand i))) = _
  rw [Finset.sum_range_sub (fun i => C (demandPrefix L.demand i))]
  simp

theorem payment_increment_identity {C : ℝ → ℝ} (h0 : C 0 = 0) :
    L.payment C = ∑ i ∈ Finset.range h, L.increment C i * L.throughput i := by
  have h := weighted_differences L.throughput (L.increment C) h
  simp only [L.increment_prefix, h0, sub_zero, L.terminal, zero_mul, sub_zero] at h
  exact h

/-- The successive concave cost increments form a feasible set-function
lower bound on every subset of the requests. -/
theorem subset_increments {C : ℝ → ℝ} (h0 : C 0 = 0)
    (concave : ConcaveOn ℝ (Set.Icc 0 (demandPrefix L.demand h)) C)
    (S : Finset ℕ) {k : ℕ} (hk : k ≤ h) :
    (∑ i ∈ Finset.range k, if i ∈ S then L.increment C i else 0) ≤
      C (∑ i ∈ Finset.range k, if i ∈ S then L.demand i else 0) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
      have kh : k < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have ih' := ih kh.le
      by_cases hS : k ∈ S
      · have selected0 : 0 ≤ ∑ i ∈ Finset.range k, if i ∈ S then L.demand i else 0 := by
          apply Finset.sum_nonneg
          intro i hi
          split_ifs <;> first | exact (L.demand_pos i ((Finset.mem_range.mp hi).trans kh)).le | exact le_rfl
        have selected_le : (∑ i ∈ Finset.range k, if i ∈ S then L.demand i else 0) ≤
            demandPrefix L.demand k := by
          apply Finset.sum_le_sum
          intro i hi
          split_ifs <;> first | exact le_rfl | exact (L.demand_pos i ((Finset.mem_range.mp hi).trans kh)).le
        have diminishing := concave_diminishing concave selected0 selected_le (L.demand_pos k kh).le
          (by rw [← demandPrefix_succ]; exact L.demandPrefix_le_total hk)
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [ite_eq_left hS]
        unfold increment at ih' ⊢
        rw [demandPrefix_succ]
        linarith
      · simpa only [Finset.sum_range_succ, ite_eq_right hS, add_zero] using ih'


theorem subset_increments_fin {C : ℝ → ℝ} (h0 : C 0 = 0)
    (concave : ConcaveOn ℝ (Set.Icc 0 (demandPrefix L.demand h)) C)
    (S : Finset (Fin h)) :
    (∑ i ∈ S, L.increment C i.val) ≤ C (∑ i ∈ S, L.demand i.val) := by
  have original := L.subset_increments h0 concave (S.image Fin.val) (k := h) le_rfl
  rw [Finset.sum_range, Finset.sum_range] at original
  have member : ∀ i : Fin h, i.val ∈ S.image Fin.val ↔ i ∈ S := by
    intro i
    constructor
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      have ji : j = i := Fin.ext he
      simpa only [ji] using hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  simp_rw [member] at original
  rw [← Finset.sum_filter, ← Finset.sum_filter] at original
  have filter : (Finset.univ : Finset (Fin h)).filter (fun i => i ∈ S) = S := by
    ext i
    simp
  simpa only [filter] using original

end ThroughputLayers
end BuyAtBulkTight.Tariff
