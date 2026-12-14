import BuyAtBulkTight.Tariff.Costs
import Mathlib.Algebra.BigOperators.Field

/-!
# One finite law supports all traffic costs

The law is fixed before a cost function is chosen.  Its two marginal
inequalities alone imply the concave and subadditive guarantees.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)

def expect (X : Ω → ℝ) : ℝ := ∑ ω, P.weight ω * X ω

def positive (X : Ω → ℝ) : ℝ := ∑ ω, if 0 < X ω then P.weight ω else 0

theorem expect_nonneg {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ P.expect X :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (P.nonnegative ω) (hX ω))

theorem expect_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : P.expect X ≤ P.expect Y :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonnegative ω))

theorem positive_nonneg (X : Ω → ℝ) : 0 ≤ P.positive X := by
  apply Finset.sum_nonneg
  intro ω _
  split_ifs <;> first | exact P.nonnegative ω | exact le_rfl

theorem positive_cost_sum {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {C : ℝ → ℝ} (h0 : C 0 = 0) :
    (∑ ω, (if 0 < X ω then P.weight ω else 0) * C (X ω)) = P.expect (C ∘ X) := by
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : 0 < X ω
  · simp [h]
  · have X0 : X ω = 0 := le_antisymm (le_of_not_gt h) (hX ω)
    simp [X0, h0]

theorem expect_eq_zero_of_positive_eq_zero {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    (hpositive : P.positive X = 0) {C : ℝ → ℝ} (h0 : C 0 = 0) :
    P.expect (C ∘ X) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro ω _
  by_cases h : 0 < X ω
  · have each : P.weight ω ≤ P.positive X := by
      simpa only [positive, ite_eq_left h] using Finset.single_le_sum (s := (Finset.univ : Finset Ω))
        (f := fun ω => if 0 < X ω then P.weight ω else 0)
        (fun i _ => by split_ifs <;> first | exact P.nonnegative i | exact le_rfl)
        (Finset.mem_univ ω)
    have pw : P.weight ω = 0 := le_antisymm (by simpa [hpositive] using each) (P.nonnegative ω)
    simp [pw]
  · have X0 : X ω = 0 := le_antisymm (le_of_not_gt h) (hX ω)
    simp [Function.comp_def, X0, h0]

/-- Jensen is applied after dividing only the positive atoms by `a` and
putting the unused mass at zero.  Continuity at zero is not required. -/
theorem concave_marginal_bound {X : Ω → ℝ} {a d D : ℝ} {C : ℝ → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hXD : ∀ ω, X ω ≤ D)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdD : d ≤ D)
    (support : P.positive X ≤ a) (mean : P.expect X ≤ a * d)
    (h0 : C 0 = 0) (mono : MonotoneOn C (Set.Icc 0 D))
    (concave : ConcaveOn ℝ (Set.Icc 0 D) C) :
    P.expect (C ∘ X) ≤ a * C d := by
  classical
  by_cases ha0 : a = 0
  · have hpos : P.positive X = 0 :=
      le_antisymm (by simpa [ha0] using support) (P.positive_nonneg X)
    simp [P.expect_eq_zero_of_positive_eq_zero hX hpos h0, ha0]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let q : Ω → ℝ := fun ω => (if 0 < X ω then P.weight ω else 0) / a
    have q0 : ∀ ω, 0 ≤ q ω := by
      intro ω
      unfold q
      apply div_nonneg _ ha
      split_ifs <;> first | exact P.nonnegative ω | exact le_rfl
    have qsum : (∑ ω, q ω) = P.positive X / a := by
      simp only [q, ← Finset.sum_div, positive]
    have qle : (∑ ω, q ω) ≤ 1 := by rw [qsum]; exact (div_le_one hap).mpr support
    have qcost : (∑ ω, q ω * C (X ω)) = P.expect (C ∘ X) / a := by
      simp only [q, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [P.positive_cost_sum hX h0]
    have qmean : (∑ ω, q ω * X ω) = P.expect X / a := by
      simpa only [Function.comp_id, Function.id_comp, id_eq] using
        (show (∑ ω, q ω * id (X ω)) = P.expect (id ∘ X) / a from by
          simp only [q, div_mul_eq_mul_div, ← Finset.sum_div]
          rw [P.positive_cost_sum hX (C := id) rfl])
    have mean0 : 0 ≤ P.expect X / a := div_nonneg (P.expect_nonneg hX) ha
    have meand : P.expect X / a ≤ d := (div_le_iff₀ hap).mpr (by simpa only [mul_comm] using mean)
    have hj := concave.map_add_sum_le (t := Finset.univ) (w := q) (p := X)
      (v := 1 - ∑ ω, q ω) (q := (0 : ℝ)) (fun ω _ => q0 ω)
      (by ring) (fun ω _ => ⟨hX ω, hXD ω⟩) (sub_nonneg.mpr qle) ⟨le_rfl, hd.trans hdD⟩
    simp only [smul_eq_mul, h0, mul_zero, zero_add] at hj
    rw [qcost, qmean] at hj
    have hm := mono ⟨mean0, meand.trans hdD⟩ ⟨hd, hdD⟩ meand
    have result := (div_le_iff₀ hap).mp (hj.trans hm)
    simpa [mul_comm] using result

/-- The same law and the same two marginals give twice the concave bound
for every nondecreasing subadditive tariff on `[0,D]`. -/
theorem subadditive_marginal_bound {X : Ω → ℝ} {a d D : ℝ} {C : ℝ → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hXD : ∀ ω, X ω ≤ D)
    (hd : 0 < d) (hdD : d ≤ D)
    (support : P.positive X ≤ a) (mean : P.expect X ≤ a * d)
    (h0 : C 0 = 0) (mono : MonotoneOn C (Set.Icc 0 D))
    (subadditive : SubadditiveOn D C) :
    P.expect (C ∘ X) ≤ 2 * a * C d := by
  classical
  have Cd0 : 0 ≤ C d := by
    have h := mono ⟨le_rfl, (le_of_lt hd).trans hdD⟩ ⟨le_of_lt hd, hdD⟩ (le_of_lt hd)
    simpa only [h0] using h
  have pointwise := P.expect_mono (fun ω => subadditive_piece_bound subadditive h0 mono
    (hX ω) (hXD ω) hd hdD)
  have formula : P.expect (fun ω => C d * ((if 0 < X ω then 1 else 0) + X ω / d)) =
      C d * (P.positive X + P.expect X / d) := by
    unfold expect positive
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    congr 1
    · apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> ring
    · apply Finset.sum_congr rfl
      intro ω _
      ring
  rw [formula] at pointwise
  have meand : P.expect X / d ≤ a := (div_le_iff₀ hd).mpr (by simpa [mul_comm] using mean)
  calc
    P.expect (C ∘ X) ≤ C d * (P.positive X + P.expect X / d) := pointwise
    _ ≤ C d * (a + a) := mul_le_mul_of_nonneg_left (add_le_add support meand) Cd0
    _ = _ := by ring

end FiniteLaw
end BuyAtBulkTight.Tariff
