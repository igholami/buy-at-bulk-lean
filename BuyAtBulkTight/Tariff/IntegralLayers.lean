import BuyAtBulkTight.Tariff.Layers

/-! The layer benchmark agrees exactly with integral traffic costs. -/

noncomputable section
namespace BuyAtBulkTight.Tariff.ThroughputLayers

open scoped BigOperators

variable {h : ℕ} (L : ThroughputLayers h)

theorem throughput_antitone {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h) :
    L.throughput j ≤ L.throughput i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      exact (L.decreasing j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj)).trans
        (ih (Nat.le_of_succ_le hj))

theorem integral_cutoff (integral : ∀ i < h, L.throughput i = 0 ∨ L.throughput i = 1) :
    ∃ r ≤ h, ∀ i ≤ h, L.throughput i = if i < r then 1 else 0 := by
  let ex : ∃ r, L.throughput r = 0 := ⟨h, L.terminal⟩
  let r := Nat.find ex
  have rh : r ≤ h := Nat.find_min' ex L.terminal
  have zr : L.throughput r = 0 := Nat.find_spec ex
  refine ⟨r, rh, ?_⟩
  intro i ih
  by_cases hir : i < r
  · have hi : i < h := hir.trans_le rh
    have zi := integral i hi
    have nzero : L.throughput i ≠ 0 := Nat.find_min ex hir
    simp only [ite_eq_left hir]
    exact zi.resolve_left nzero
  · rw [ite_eq_right hir]
    by_cases ieq : i = h
    · simpa [ieq] using L.terminal
    · have hi : i < h := lt_of_le_of_ne ih ieq
      have bound := L.throughput_antitone (Nat.le_of_not_gt hir) ih
      rw [zr] at bound
      exact le_antisymm bound (L.nonnegative i hi)

theorem integral_payment (integral : ∀ i < h, L.throughput i = 0 ∨ L.throughput i = 1)
    {C : ℝ → ℝ} (h0 : C 0 = 0) :
    L.payment C = C (∑ i ∈ Finset.range h, if L.throughput i = 1 then L.demand i else 0) := by
  obtain ⟨r, rh, rep⟩ := L.integral_cutoff integral
  have actual : (∑ i ∈ Finset.range h, if L.throughput i = 1 then L.demand i else 0) =
      demandPrefix L.demand r := by
    have sets : (Finset.range h).filter (fun i => i < r) = Finset.range r := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    calc
      _ = ∑ i ∈ Finset.range h, if i < r then L.demand i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [rep i (Finset.mem_range.mp hi).le]
        split_ifs <;> simp_all
      _ = _ := by rw [← Finset.sum_filter, sets]; rfl
  rw [actual]
  have widths : ∀ j < h, L.width j = if j + 1 = r then 1 else 0 := by
    intro j hj
    unfold width
    rw [rep j hj.le, rep (j + 1) (Nat.succ_le_of_lt hj)]
    split_ifs <;> first | omega | norm_num
  by_cases r0 : r = 0
  · unfold payment
    have wz : ∀ j ∈ Finset.range h, L.width j * C (L.load j) = 0 := by
      intro j hj
      rw [widths j (Finset.mem_range.mp hj)]
      simp [r0]
    rw [Finset.sum_eq_zero wz]
    simp [r0, h0]
  · have rp : 0 < r := Nat.pos_of_ne_zero r0
    have rm : r - 1 < h := by omega
    have rstep : r - 1 + 1 = r := by omega
    unfold payment
    rw [Finset.sum_eq_single (r - 1)]
    · rw [widths _ rm]
      simp [rstep, load]
    · intro j hj hne
      rw [widths j (Finset.mem_range.mp hj)]
      have hne' : j + 1 ≠ r := by omega
      simp [hne']
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr rm))

end BuyAtBulkTight.Tariff.ThroughputLayers
