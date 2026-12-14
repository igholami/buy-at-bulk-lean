import BuyAtBulkTight.Solver.WeightEncoding
import BuyAtBulkTight.Solver.CombinatorialRun

set_option autoImplicit false

/-!
The integer weight representation preserves every price share used by the
actual feedback algorithm. Both numerator and common denominator have explicit
binary size bounds; no machine running-time assumption is used here.
-/

noncomputable section
namespace BuyAtBulkTight.Solver.WeightEncoding
open scoped BigOperators
variable {h : ℕ}

def scaledTotal (k T : ℕ) (used : ℕ → Fin h → Bool) (t : ℕ) : ℕ :=
  ∑ i, scaledWeight k T used t i

theorem scaledTotal_pos (hh : 0 < h) (k T : ℕ) (hk : 0 < k)
    (used : ℕ → Fin h → Bool) (t : ℕ) : 0 < scaledTotal k T used t := by
  exact (scaledWeight_pos k T hk used t ⟨0, hh⟩).trans_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

theorem scaledTotal_le (k T : ℕ) (used : ℕ → Fin h → Bool)
    (t : ℕ) (ht : t ≤ T) : scaledTotal k T used t ≤ h * (k + 1) ^ T := by
  calc
    _ ≤ ∑ _i : Fin h, (k + 1) ^ T :=
      Finset.sum_le_sum fun i _ => scaledWeight_le k T used t ht i
    _ = _ := by simp

theorem scaledTotal_size (k T : ℕ) (used : ℕ → Fin h → Bool)
    (t : ℕ) (ht : t ≤ T) :
    (scaledTotal k T used t).size ≤ h.size + T * (k + 1).size + 1 := by
  have hp : h * (k + 1) ^ T ≤ 2 ^ (h.size + T * (k + 1).size) := by
    calc
      _ ≤ 2 ^ h.size * (2 ^ (k + 1).size) ^ T :=
        Nat.mul_le_mul (Nat.lt_size_self _).le
          (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm (k + 1).size T]
  have hs := Nat.size_le_size ((scaledTotal_le k T used t ht).trans hp)
  rwa [Nat.size_pow] at hs

theorem scaledTotal_real (k T : ℕ) (hk : 0 < k) (used : ℕ → Fin h → Bool)
    (t : ℕ) (ht : t ≤ T) :
    (scaledTotal k T used t : ℝ) =
      (k : ℝ) ^ T * PriceWeights.mass (1 / (k : ℝ)) used t := by
  simp only [scaledTotal, Nat.cast_sum, scaledWeight_real k T hk used t ht,
    PriceWeights.mass, Finset.mul_sum]

/-- Common scaling preserves the actual normalized price vector. -/
theorem share_eq_integer_ratio (k T : ℕ) (hk : 0 < k) (used : ℕ → Fin h → Bool)
    (t : ℕ) (ht : t ≤ T) (i : Fin h) :
    PriceWeights.share (1 / (k : ℝ)) used t i =
      (scaledWeight k T used t i : ℝ) / (scaledTotal k T used t : ℝ) := by
  rw [scaledWeight_real k T hk used t ht, scaledTotal_real k T hk used t ht]
  have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  exact (mul_div_mul_left _ _ (pow_ne_zero _ hkn)).symm

def rationalShare (k T : ℕ) (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) : ℚ :=
  (scaledWeight k T used t i : ℚ) / (scaledTotal k T used t : ℚ)

theorem rationalShare_cast (k T : ℕ) (hk : 0 < k) (used : ℕ → Fin h → Bool)
    (t : ℕ) (ht : t ≤ T) (i : Fin h) :
    (rationalShare k T used t i : ℝ) = PriceWeights.share (1 / (k : ℝ)) used t i := by
  rw [share_eq_integer_ratio k T hk used t ht i]
  simp [rationalShare]

theorem integerWeight_succ (k T a : ℕ) (ha : a < T) :
    k * integerWeight k T (a + 1) = (k + 1) * integerWeight k T a := by
  have hs : T - a = T - (a + 1) + 1 := by omega
  simp only [integerWeight, pow_succ, hs]
  ring

theorem scaledWeight_succ_used (k T : ℕ) (used : ℕ → Fin h → Bool)
    (t : ℕ) (ht : t < T) (i : Fin h) (hi : used t i = true) :
    k * scaledWeight k T used (t + 1) i = (k + 1) * scaledWeight k T used t i := by
  unfold scaledWeight
  rw [PriceWeights.count_succ, hi]
  exact integerWeight_succ k T _ ((count_le_rounds used t i).trans_lt ht)

theorem scaledWeight_succ_unused (k T : ℕ) (used : ℕ → Fin h → Bool)
    (t : ℕ) (i : Fin h) (hi : used t i = false) :
    scaledWeight k T used (t + 1) i = scaledWeight k T used t i := by
  simp [scaledWeight, PriceWeights.count_succ, hi]

/-- The feedback algorithm's prices use precisely these integer ratios. -/
theorem roundShares_eq_integer_ratio {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Fin h → Type}
    (lp : BuyAtBulkTight.Rounding.FinitePathLP G (Fin h) P) (demand : Fin h → ℝ)
    (k T : ℕ) (hk : 0 < k) (t : ℕ) (ht : t ≤ T) (i : Fin h) (v : V) :
    CombinatorialRun.roundShares lp demand (1 / (k : ℝ)) t i v =
      lp.buying v *
        ((scaledWeight k T (CombinatorialRun.used lp demand (1 / (k : ℝ)) v) t i : ℝ) /
          (scaledTotal k T (CombinatorialRun.used lp demand (1 / (k : ℝ)) v) t : ℝ)) := by
  rw [CombinatorialRun.roundShares_eq, share_eq_integer_ratio k T hk _ t ht i]

end BuyAtBulkTight.Solver.WeightEncoding
