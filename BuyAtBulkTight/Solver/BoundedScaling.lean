import BuyAtBulkTight.Solver.BoundedParameters
import BuyAtBulkTight.Solver.BottleneckScale

/-! The two scaled-optimum bounds and the actual bounded-instance run used
in Section 13. Every comparison is with the same transported feasible flow. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.ResourceSystem
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  {S : ResourceSystem R h P} {r : ℕ}

theorem CostSupport.bounded_scaled_comparator (support : S.CostSupport r)
    (A K : ℕ) (hh : 0 < h) (hK : 0 < K) {Z : ℝ} (hZ : 0 < Z)
    (f : S.FractionalRouting) (lower : Z ≤ f.cost) (upper : f.cost ≤ (A : ℝ) * Z) :
    (costScale r h K : ℝ) ≤ (S.toRounded (costScale r h K) Z f).cost ∧
    (S.toRounded (costScale r h K) Z f).cost ≤
      min ((1 + (1 : ℝ) / K) * ((costScale r h K : ℝ) / Z * f.cost))
        (((A : ℝ) + 1) * (costScale r h K : ℝ)) := by
  let Q := costScale r h K
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have scaleLower : (Q : ℝ) ≤ (Q : ℝ) / Z * f.cost := by
    calc
      _ = (Q : ℝ) / Z * Z := by field_simp [hZ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)
  have scaleUpper : (Q : ℝ) / Z * f.cost ≤ (A : ℝ) * Q := by
    calc
      _ ≤ (Q : ℝ) / Z * ((A : ℝ) * Z) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ = _ := by field_simp [hZ.ne']
  have error : (r : ℝ) + (h : ℝ) * r ≤ (Q : ℝ) := by
    calc
      _ ≤ 2 * (r : ℝ) * h := by nlinarith
      _ ≤ (2 * (r : ℝ) * h) * K := by
        have := mul_le_mul_of_nonneg_left hk1 (show (0 : ℝ) ≤ 2 * (r : ℝ) * h by positivity)
        simpa only [mul_one] using this
      _ = _ := by simp [Q, costScale, Nat.cast_mul]
  refine ⟨scaleLower.trans (S.toRounded_cost_lower Q Z f), le_min ?_ ?_⟩
  · exact support.toRounded_cost_relative K hK hh hZ f lower
  · have rounded := support.toRounded_cost_upper Q hZ f
    change (S.toRounded Q Z f).cost ≤ _
    nlinarith

variable (S)

def boundedScaledRun (r A K : ℕ) (hr : 0 < r) (hh : 0 < h) (hA : 0 < A)
    (hK : 4 ≤ K) (Z : ℝ)
    (oracle : (S.rounded (costScale r h K) Z).ExcessOracle (boundedDenominator r h A K)) :
    (S.rounded (costScale r h K) Z).FractionalRouting :=
  (S.rounded (costScale r h K) Z).solveBounded r A K hr hh hA hK oracle

theorem boundedScaledRun_approximation (r A K : ℕ) (support : S.CostSupport r)
    (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 4 ≤ K)
    {Z : ℝ} (hZ : 0 < Z) (bound : ∀ v, S.buying v ≤ (A : ℝ) * Z)
    (oracle : (S.rounded (costScale r h K) Z).ExcessOracle (boundedDenominator r h A K))
    (f : S.FractionalRouting) (lower : Z ≤ f.cost) :
    (S.boundedScaledRun r A K hr hh hA hK Z oracle).cost ≤
      (1 + 6 * ((1 : ℝ) / K)) * (S.toRounded (costScale r h K) Z f).cost := by
  let Q := costScale r h K
  have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have scaledLower : (Q : ℝ) ≤ (S.toRounded Q Z f).cost := by
    calc
      _ = (Q : ℝ) / Z * Z := by field_simp [hZ.ne']
      _ ≤ (Q : ℝ) / Z * f.cost := mul_le_mul_of_nonneg_left lower (by positivity)
      _ ≤ _ := S.toRounded_cost_lower Q Z f
  have roundedCap : ∀ v, (S.rounded Q Z).buying v ≤ (A : ℝ) * Q :=
    fun v => roundedCoefficient_bounded Q A hZ (bound v)
  exact (S.rounded Q Z).solveBounded_approximation r A K (support.rounded Q Z)
    hr hh hA hK oracle Q hq roundedCap (S.toRounded Q Z f) scaledLower

theorem boundedScaledRun_cost_cap (r A K : ℕ) (support : S.CostSupport r)
    (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 4 ≤ K)
    {Z : ℝ} (hZ : 0 < Z) (bound : ∀ v, S.buying v ≤ (A : ℝ) * Z)
    (oracle : (S.rounded (costScale r h K) Z).ExcessOracle (boundedDenominator r h A K))
    (f : S.FractionalRouting) (lower : Z ≤ f.cost) (upper : f.cost ≤ (A : ℝ) * Z) :
    (S.boundedScaledRun r A K hr hh hA hK Z oracle).cost ≤
      (1 + 6 * ((1 : ℝ) / K)) * (((A : ℝ) + 1) * (costScale r h K : ℝ)) := by
  have comparison := support.bounded_scaled_comparator A K hh (by omega) hZ f lower upper
  exact (S.boundedScaledRun_approximation r A K support hr hh hA hK hZ bound oracle f lower).trans
    (mul_le_mul_of_nonneg_left (comparison.2.trans (min_le_right _ _)) (by positivity))

theorem boundedScaledRun_original_comparison (r A K : ℕ) (support : S.CostSupport r)
    (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 4 ≤ K)
    {Z : ℝ} (hZ : 0 < Z) (bound : ∀ v, S.buying v ≤ (A : ℝ) * Z)
    (oracle : (S.rounded (costScale r h K) Z).ExcessOracle (boundedDenominator r h A K))
    (f : S.FractionalRouting) (lower : Z ≤ f.cost) :
    (S.boundedScaledRun r A K hr hh hA hK Z oracle).cost ≤
      ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) *
        ((costScale r h K : ℝ) / Z * f.cost) := by
  have run := S.boundedScaledRun_approximation r A K support hr hh hA hK hZ bound oracle f lower
  have rounding := support.toRounded_cost_relative K (by omega) hh hZ f lower
  calc
    _ ≤ (1 + 6 * ((1 : ℝ) / K)) * (S.toRounded (costScale r h K) Z f).cost := run
    _ ≤ (1 + 6 * ((1 : ℝ) / K)) *
        ((1 + (1 : ℝ) / K) * ((costScale r h K : ℝ) / Z * f.cost)) :=
      mul_le_mul_of_nonneg_left rounding (by positivity)
    _ = _ := by ring

end BuyAtBulkTight.Solver.Sequential.ResourceSystem

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.CostSupport.bounded_scaled_comparator
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.boundedScaledRun_original_comparison
