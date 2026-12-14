import BuyAtBulkTight.Solver.SequentialDuality

set_option autoImplicit false

/-! Zeroing prices at openings at least one preserves an optimal dual value. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P)

theorem distance_price_drop (i : Fin h) (p q : R → ℝ) (hle : ∀ v, q v ≤ p v) :
    S.distance i p - ∑ v, (p v-q v) ≤ S.distance i q := by
  classical
  apply Finset.le_inf'
  intro path _
  have hs : (∑ v ∈ S.uses i path, (p v-q v)) ≤ ∑ v, (p v-q v) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => sub_nonneg.mpr (hle v))
  have he : S.pathCost i p path = S.pathCost i q path + ∑ v ∈ S.uses i path, (p v-q v) := by
    simp only [pathCost, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hd := S.distance_le_path i p path
  linarith

def saturatedMask (_system : ResourceSystem R h P) (x p : R → ℝ) (v : R) : ℝ := if 1 ≤ x v then 0 else p v

theorem saturatedMask_nonneg (x p : R → ℝ) (hp : ∀ v, 0 ≤ p v) (v : R) :
    0 ≤ S.saturatedMask x p v := by unfold saturatedMask; split_ifs; rfl; exact hp v

theorem saturatedMask_le (x p : R → ℝ) (hp : ∀ v, 0 ≤ p v) (v : R) :
    S.saturatedMask x p v ≤ p v := by unfold saturatedMask; split_ifs; exact hp v; rfl

theorem saturatedMask_dual (i : Fin h) (x p : R → ℝ) (hp : ∀ v, 0 ≤ p v) :
    S.distance i p - ∑ v, p v*x v ≤
      S.distance i (S.saturatedMask x p) - ∑ v, S.saturatedMask x p v*x v := by
  have hd := S.distance_price_drop i p (S.saturatedMask x p) (S.saturatedMask_le x p hp)
  have hx : (∑ v, (p v-S.saturatedMask x p v)) ≤ ∑ v, (p v-S.saturatedMask x p v)*x v := by
    apply Finset.sum_le_sum
    intro v _
    unfold saturatedMask
    split_ifs with hv
    · simp only [sub_zero]
      have hh := mul_le_mul_of_nonneg_left hv (hp v)
      simpa only [mul_one] using hh
    · simp
  simp only [sub_mul, Finset.sum_sub_distrib] at hx
  rw [Finset.sum_sub_distrib] at hd
  linarith

def responseFromIdentity (i : Fin h) (x : R → ℝ) (flow : UnitFlow (P i)) (price : R → ℝ)
    (nonneg : ∀ v, 0 ≤ price v) (bound : ∀ v, price v ≤ S.buying v)
    (identity : S.excessCost i x flow = S.distance i price - ∑ v, price v*x v) : S.ExcessResponse i x where
  flow := flow
  price := S.saturatedMask x price
  price_nonneg := S.saturatedMask_nonneg x price nonneg
  price_le := fun v => (S.saturatedMask_le x price nonneg v).trans (bound v)
  saturated_zero v hv := by simp [saturatedMask,hv]
  primal_dual := by
    apply le_antisymm
    · rw [identity]
      exact S.saturatedMask_dual i x price nonneg
    · exact S.excess_weak_duality i x _ (S.saturatedMask_nonneg x price nonneg)
        (fun v => (S.saturatedMask_le x price nonneg v).trans (bound v)) flow

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
