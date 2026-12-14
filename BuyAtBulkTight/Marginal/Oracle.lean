import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# A finite pricing oracle and one actual multiplicative update

The oracle returns an object, not a distribution. Its only quantitative
promise is a bound on the weighted usage at the submitted nonnegative
prices. Padding those prices bounds every coordinate of that response,
independently of the smallest positive fractional opening or load.
-/

namespace BuyAtBulkTight.Marginal
open scoped BigOperators
noncomputable section

structure PricingOracle {I O : Type*} [Fintype I] (usage : O → I → ℝ) (K : ℝ) where
  choose : (z : I → ℝ) → (∀ i, 0 ≤ z i) → O
  nonnegative : ∀ z hz i, 0 ≤ usage (choose z hz) i
  weighted : ∀ z hz, (∑ i, z i * usage (choose z hz) i) ≤ K * ∑ i, z i

structure PositiveWeights (I : Type*) where
  value : I → ℝ
  positive : ∀ i, 0 < value i

namespace PositiveWeights
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def total (w : PositiveWeights I) : ℝ := ∑ i, w.value i

theorem le_total (w : PositiveWeights I) (i : I) : w.value i ≤ w.total :=
  Finset.single_le_sum (fun j _ => (w.positive j).le) (Finset.mem_univ i)

theorem total_pos (w : PositiveWeights I) : 0 < w.total :=
  (w.positive (Classical.choice ‹Nonempty I›)).trans_le (w.le_total _)

def initial : PositiveWeights I := ⟨fun _ => 1, fun _ => by norm_num⟩

@[simp] theorem total_initial : (initial : PositiveWeights I).total = Fintype.card I := by
  simp [total, initial]

def prices (w : PositiveWeights I) (c : ℝ) (i : I) : ℝ :=
  w.value i + w.total / (c * Fintype.card I)

theorem prices_nonneg (w : PositiveWeights I) (c : ℝ) (hc : 0 < c) :
    ∀ i, 0 ≤ w.prices c i := by
  intro i
  exact add_nonneg (w.positive i).le
    (div_nonneg w.total_pos.le (mul_nonneg hc.le (Nat.cast_nonneg _)))

theorem prices_ge (w : PositiveWeights I) (c : ℝ) (hc : 0 < c) (i : I) :
    w.value i ≤ w.prices c i := by
  exact le_add_of_nonneg_right (div_nonneg w.total_pos.le (by positivity))

theorem floor_le_prices (w : PositiveWeights I) (c : ℝ) (i : I) :
    w.total / (c * Fintype.card I) ≤ w.prices c i :=
  le_add_of_nonneg_left (w.positive i).le

theorem sum_prices (w : PositiveWeights I) (c : ℝ) (hc : 0 < c) :
    (∑ i, w.prices c i) = (1 + 1/c)*w.total := by
  have hm : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold prices
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change w.total + (Fintype.card I : ℝ) * (w.total / (c * Fintype.card I)) = _
  field_simp

end PositiveWeights

def amplitude (I : Type*) [Fintype I] (c K : ℝ) : ℝ :=
  (c+1) * Fintype.card I * K

theorem amplitude_pos {I : Type*} [Fintype I] [Nonempty I]
    (c K : ℝ) (hc : 0 < c) (hK : 0 < K) : 0 < amplitude I c K := by
  unfold amplitude
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  positivity

namespace PricingOracle
variable {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {usage : O → I → ℝ} {K : ℝ} (oracle : PricingOracle usage K)
  (c : ℝ) (hc : 0 < c) (w : PositiveWeights I)

def response : O := oracle.choose (w.prices c) (w.prices_nonneg c hc)

theorem response_nonneg (i : I) : 0 ≤ usage (oracle.response c hc w) i :=
  oracle.nonnegative _ _ i

theorem response_weighted :
    (∑ i, w.prices c i * usage (oracle.response c hc w) i) ≤ (1+1/c)*K*w.total := by
  have h := oracle.weighted (w.prices c) (w.prices_nonneg c hc)
  rw [w.sum_prices c hc] at h
  change (∑ i, w.prices c i * usage (oracle.choose (w.prices c) (w.prices_nonneg c hc)) i) ≤ _
  calc
    _ ≤ K*((1+1/c)*w.total) := h
    _ = _ := by ring

theorem response_unpadded :
    (∑ i, w.value i * usage (oracle.response c hc w) i) ≤ (1+1/c)*K*w.total := by
  apply (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (w.prices_ge c hc i) (oracle.response_nonneg c hc w i))).trans
  exact oracle.response_weighted c hc w

theorem response_coordinate (i : I) :
    usage (oracle.response c hc w) i ≤ amplitude I c K := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hsingle : w.prices c i * usage (oracle.response c hc w) i ≤
      ∑ j, w.prices c j * usage (oracle.response c hc w) j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (w.prices_nonneg c hc j)
      (oracle.response_nonneg c hc w j)) (Finset.mem_univ i)
  have hfloor := (mul_le_mul_of_nonneg_right (w.floor_le_prices c i)
    (oracle.response_nonneg c hc w i)).trans (hsingle.trans (oracle.response_weighted c hc w))
  have hscaled := mul_le_mul_of_nonneg_left hfloor (mul_pos hc hm).le
  have hid : (c * Fintype.card I) *
      (w.total / (c * Fintype.card I) * usage (oracle.response c hc w) i) =
      w.total * usage (oracle.response c hc w) i := by field_simp
  have hid' : (c * Fintype.card I) * ((1+1/c)*K*w.total) =
      w.total * amplitude I c K := by unfold amplitude; field_simp
  rw [hid, hid'] at hscaled
  exact (mul_le_mul_iff_right₀ w.total_pos).mp hscaled

def update (hK : 0 < K) : PositiveWeights I where
  value i := w.value i * (1 + usage (oracle.response c hc w) i / (c*amplitude I c K))
  positive i := mul_pos (w.positive i) (by
    have hr := oracle.response_nonneg c hc w i
    have hA := amplitude_pos (I := I) c K hc hK
    positivity)

theorem update_total (hK : 0 < K) :
    (oracle.update c hc w hK).total = w.total +
      (∑ i, w.value i * usage (oracle.response c hc w) i)/(c*amplitude I c K) := by
  simp only [PositiveWeights.total, update, mul_add, mul_one, ← mul_div_assoc,
    Finset.sum_add_distrib, Finset.sum_div]

theorem update_total_le (hK : 0 < K) :
    (oracle.update c hc w hK).total ≤ w.total *
      (1 + (1+1/c)*K/(c*amplitude I c K)) := by
  rw [oracle.update_total]
  have hA := amplitude_pos (I := I) c K hc hK
  have h := div_le_div_of_nonneg_right (oracle.response_unpadded c hc w)
    (mul_pos hc hA).le
  calc
    _ ≤ w.total + ((1+1/c)*K*w.total)/(c*amplitude I c K) := add_le_add (le_refl _) h
    _ = _ := by ring

end PricingOracle
end
end BuyAtBulkTight.Marginal
