import BuyAtBulkTight.Solver.BottleneckScale
import BuyAtBulkTight.WordRam.PeriodicGrid
import Mathlib.Data.Rat.Cast.Order

/-!
# Exact rational selection of the Section 13 power-of-two scale

The rational minimax operations below compute the same finite bottleneck
as the real specification. The binary exponent is determined by integer
bit lengths and a rational comparison, with exact handling of zero.
The graph search implementing this finite specification is a separate
execution refinement.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Solver.Sequential.ResourceSystem
open scoped NNReal NNRat
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  {S : ResourceSystem R h P}

/-- The rational coefficients of an input, with their exact real interpretation. -/
structure RationalCosts (S : ResourceSystem R h P) where
  buying : R → ℚ≥0
  rental : Fin h → R → ℚ≥0
  buying_eq : ∀ v, (buying v : ℝ) = S.buying v
  rental_eq : ∀ i v, (rental i v : ℝ) = S.rental i v

namespace RationalCosts
variable (C : RationalCosts S)

def path (i : Fin h) (p : P i) : ℚ≥0 :=
  (S.uses i p).sup fun v => max (C.buying v) (C.rental i v)

def request (i : Fin h) : ℚ≥0 :=
  Finset.univ.inf' Finset.univ_nonempty (C.path i)

def bottleneck (hh : 0 < h) : ℚ≥0 :=
  Finset.univ.sup' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ C.request

theorem path_cast (i : Fin h) (p : P i) :
    (C.path i p : ℝ≥0) = S.pathBottleneck i p := by
  unfold path pathBottleneck
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder
    ((↑) : ℚ≥0 → ℝ≥0) NNRat.cast_mono (by simp)]
  congr 1
  funext v
  apply Subtype.ext
  simp only [Function.comp_apply, NNRat.cast_max]
  change max (C.buying v : ℝ) (C.rental i v : ℝ) = _
  rw [C.buying_eq, C.rental_eq]

theorem request_cast (i : Fin h) :
    (C.request i : ℝ≥0) = S.requestBottleneck i := by
  unfold request requestBottleneck
  rw [Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty
    ((↑) : ℚ≥0 → ℝ≥0) (fun x y => NNRat.cast_min x y)]
  congr 1
  funext p
  exact C.path_cast i p

theorem bottleneck_cast (hh : 0 < h) :
    (C.bottleneck hh : ℝ≥0) = S.bottleneck hh := by
  unfold bottleneck ResourceSystem.bottleneck
  rw [Finset.apply_sup'_eq_sup'_comp _
    ((↑) : ℚ≥0 → ℝ≥0) (fun x y => NNRat.cast_max x y)]
  congr 1
  funext i
  exact C.request_cast i

theorem bottleneck_real (hh : 0 < h) :
    ((C.bottleneck hh : ℚ) : ℝ) = (S.bottleneck hh : ℝ) := by
  exact congrArg (fun x : ℝ≥0 => (x : ℝ)) (C.bottleneck_cast hh)

/-- The exact rational scale. Zero is retained rather than exponent-normalized. -/
def scale (hh : 0 < h) : ℚ :=
  if C.bottleneck hh = 0 then 0 else
    (2 : ℚ) ^ WordRam.rationalExponent (C.bottleneck hh : ℚ)

theorem scale_nonneg (hh : 0 < h) : 0 ≤ C.scale hh := by
  unfold scale
  split_ifs
  · exact le_refl 0
  · positivity

theorem scale_zero_iff (hh : 0 < h) : C.scale hh = 0 ↔ C.bottleneck hh = 0 := by
  unfold scale
  split_ifs with zero
  · exact iff_of_true rfl zero
  · simp [zero, zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]

theorem scale_bounds (hh : 0 < h) (nonzero : C.bottleneck hh ≠ 0) :
    0 < C.scale hh ∧ C.scale hh ≤ (C.bottleneck hh : ℚ) ∧
      (C.bottleneck hh : ℚ) < 2 * C.scale hh := by
  have positive : (0 : ℚ) < (C.bottleneck hh : ℚ) := by
    exact_mod_cast (lt_of_le_of_ne (show (0 : ℚ≥0) ≤ C.bottleneck hh from zero_le)
      (Ne.symm nonzero))
  have bounds := WordRam.rationalExponent_bounds (C.bottleneck hh : ℚ) positive
  rw [scale, ite_eq_right nonzero]
  refine ⟨by positivity, bounds.1, ?_⟩
  simpa only [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, mul_comm] using bounds.2

theorem scale_is_largest_power (hh : 0 < h) (nonzero : C.bottleneck hh ≠ 0)
    (e : ℤ) (bound : (2 : ℚ) ^ e ≤ (C.bottleneck hh : ℚ)) :
    (2 : ℚ) ^ e ≤ C.scale hh := by
  have bounds := C.scale_bounds hh nonzero
  have exponent : e ≤ WordRam.rationalExponent (C.bottleneck hh : ℚ) := by
    by_contra greater
    have step : WordRam.rationalExponent (C.bottleneck hh : ℚ) + 1 ≤ e := by omega
    have lower := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) step
    have upper := WordRam.rationalExponent_bounds (C.bottleneck hh : ℚ)
      (bounds.1.trans_le bounds.2.1)
    exact (not_lt_of_ge (lower.trans bound)) upper.2
  rw [scale, ite_eq_right nonzero]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) exponent

noncomputable section

theorem scale_comparison {r : ℕ} (support : S.CostSupport r) (hh : 0 < h)
    (nonzero : C.bottleneck hh ≠ 0) :
    (∀ f : S.FractionalRouting, (C.scale hh : ℝ) ≤ f.cost) ∧
      (S.bottleneckRouting hh).cost ≤ (4 * (r : ℝ) * h) * (C.scale hh : ℝ) := by
  have bounds := C.scale_bounds hh nonzero
  have lower : (C.scale hh : ℝ) ≤ (S.bottleneck hh : ℝ) := by
    rw [← C.bottleneck_real hh]
    exact_mod_cast bounds.2.1
  have upper : (S.bottleneck hh : ℝ) ≤ 2 * (C.scale hh : ℝ) := by
    rw [← C.bottleneck_real hh]
    exact_mod_cast bounds.2.2.le
  exact S.bottleneck_scale support hh lower upper

theorem zero_scale_optimal {r : ℕ} (support : S.CostSupport r) (hh : 0 < h)
    (zero : C.scale hh = 0) : (S.bottleneckRouting hh).cost = 0 := by
  apply S.bottleneck_zero_optimal support hh
  rw [← C.bottleneck_cast hh, (C.scale_zero_iff hh).mp zero]
  simp

end
end RationalCosts
end BuyAtBulkTight.Solver.Sequential.ResourceSystem

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.RationalCosts.scale_comparison
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.RationalCosts.zero_scale_optimal
