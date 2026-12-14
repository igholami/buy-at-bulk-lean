import BuyAtBulkTight.Execution.RationalPathCosts
import BuyAtBulkTight.Execution.RationalQuantileWords
import BuyAtBulkTight.Rounding.RetainedInstance

/-!
# Exact integer tests for the marked-prefix rule

The test is against the price strictly before the next vertex. Consequently the
integer prefix includes the crossing vertex, including when that vertex alone
costs more than the threshold. Scaling by a common denominator and the threshold
denominator is exact and has a bound in the original encoded prices.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open BuyAtBulkTight.Packing

def integerThresholdPrefix {V : Type*} (prices : V → Nat) : Nat → List V → List V
  | _, [] => []
  | target, v :: path =>
    if target = 0 then [] else v :: integerThresholdPrefix prices (target - prices v) path

theorem integerThresholdPrefix_zero {V : Type*} (prices : V → Nat) (path : List V) :
    integerThresholdPrefix prices 0 path = [] := by
  cases path <;> simp [integerThresholdPrefix]

theorem integerThresholdPrefix_length_le {V : Type*} (prices : V → Nat) (target : Nat) (path : List V) :
    (integerThresholdPrefix prices target path).length ≤ path.length := by
  induction path generalizing target with
  | nil => simp [integerThresholdPrefix]
  | cons v path ih =>
    by_cases hz : target = 0
    · simp [integerThresholdPrefix, hz]
    · simpa only [integerThresholdPrefix, hz, ite_false, List.length_cons] using
        Nat.succ_le_succ (ih (target - prices v))

theorem integerThresholdPrefix_isPrefix {V : Type*} (prices : V → Nat) (target : Nat) (path : List V) :
    List.IsPrefix (integerThresholdPrefix prices target path) path := by
  induction path generalizing target with
  | nil => exact ⟨[], rfl⟩
  | cons v path ih =>
    by_cases hz : target = 0
    · simp only [integerThresholdPrefix, hz, ite_true]
      exact List.nil_prefix
    · obtain ⟨suffix, hs⟩ := ih (target - prices v)
      exact ⟨suffix, by simpa only [integerThresholdPrefix, hz, ite_false, List.cons_append] using congrArg (List.cons v) hs⟩

theorem integerThresholdPrefix_eq_take {V : Type*} (prices : V → Nat) (target : Nat) (path : List V) :
    path.take (integerThresholdPrefix prices target path).length = integerThresholdPrefix prices target path := by
  obtain ⟨suffix, he⟩ := integerThresholdPrefix_isPrefix prices target path
  have hh := congrArg (fun xs : List V => xs.take (integerThresholdPrefix prices target path).length) he
  simpa using hh.symm

theorem integerThresholdPrefix_real {V : Type*} (prices : V → Nat) (target : Nat) (path : List V) :
    integerThresholdPrefix prices target path =
      thresholdPrefix (fun v => (prices v : ℝ)) (target : ℝ) path := by
  induction path generalizing target with
  | nil => rfl
  | cons v path ih =>
    by_cases hz : target = 0
    · simp [integerThresholdPrefix, thresholdPrefix, hz]
    · have hp : ¬ (target : ℝ) ≤ 0 := by exact_mod_cast (Nat.pos_of_ne_zero hz).not_ge
      simp only [integerThresholdPrefix, hz, ite_false, thresholdPrefix, hp]
      by_cases hle : prices v ≤ target
      · rw [ih, Nat.cast_sub hle]
      · have hge : target ≤ prices v := by omega
        have hgeR : (target : ℝ) ≤ prices v := by exact_mod_cast hge
        have hnonpos : (target : ℝ) - prices v ≤ 0 := sub_nonpos.mpr hgeR
        rw [Nat.sub_eq_zero_of_le hge, integerThresholdPrefix_zero,
          thresholdPrefix_of_nonpos _ hnonpos]

theorem thresholdPrefix_scale {V : Type*} (prices : V → ℝ) (factor : ℝ) (hfactor : 0 < factor)
    (target : ℝ) (path : List V) :
    thresholdPrefix (fun v => factor * prices v) (factor * target) path =
      thresholdPrefix prices target path := by
  induction path generalizing target with
  | nil => rfl
  | cons v path ih =>
    have ht : factor * target ≤ 0 ↔ target ≤ 0 := by
      constructor
      · intro h
        nlinarith
      · intro h
        exact mul_nonpos_of_nonneg_of_nonpos hfactor.le h
    simp only [thresholdPrefix, ht]
    split_ifs
    · rfl
    · rw [← mul_sub, ih]

theorem thresholdPrefix_congr_on {V : Type*} (prices other : V → ℝ) (target : ℝ) (path : List V)
    (heq : ∀ v ∈ path, prices v = other v) :
    thresholdPrefix prices target path = thresholdPrefix other target path := by
  induction path generalizing target with
  | nil => rfl
  | cons v path ih =>
    simp only [thresholdPrefix, heq v (by simp)]
    split_ifs
    · rfl
    · congr 1
      exact ih _ (fun u hu => heq u (by simp [hu]))

def rationalMarkedPrefix (prices : List Fraction) (threshold : Fraction) (path : List Nat) : List Nat :=
  integerThresholdPrefix
    (fun v => (scaledList prices).getD v 0 * threshold.denominator)
    (threshold.numerator * commonDenominator prices) path

theorem rationalMarkedPrefix_paper (prices : List Fraction) (threshold : Fraction) (path : List Nat)
    (hvalid : ∀ v ∈ path, v < prices.length) :
    rationalMarkedPrefix prices threshold path =
      thresholdPrefix (fun v => ((prices.getD v default).value : ℝ)) (threshold.value : ℝ) path := by
  let factor : ℝ := (commonDenominator prices : ℝ) * threshold.denominator
  have hfactor : 0 < factor := by
    apply mul_pos
    · exact_mod_cast commonDenominator_pos prices
    · exact_mod_cast threshold.positive
  have htarget : ((threshold.numerator * commonDenominator prices : Nat) : ℝ) =
      factor * (threshold.value : ℝ) := by
    have hd : (threshold.denominator : ℚ) ≠ 0 := by exact_mod_cast threshold.positive.ne'
    have he : ((threshold.numerator * commonDenominator prices : Nat) : ℚ) =
        ((commonDenominator prices : ℚ) * threshold.denominator) * threshold.value := by
      simp only [Fraction.value, Nat.cast_mul]
      field_simp
    dsimp only [factor]
    exact_mod_cast he
  unfold rationalMarkedPrefix
  rw [integerThresholdPrefix_real, htarget]
  trans thresholdPrefix (fun v => factor * ((prices.getD v default).value : ℝ))
    (factor * (threshold.value : ℝ)) path
  · apply thresholdPrefix_congr_on
    intro v hv
    have hs : ((scaledList prices).getD v 0 : ℝ) =
        (commonDenominator prices : ℝ) * ((prices.getD v default).value : ℝ) := by
      exact_mod_cast scaled_getD_cast (hvalid v hv)
    rw [Nat.cast_mul, hs]
    dsimp only [factor]
    ring
  · exact thresholdPrefix_scale _ _ hfactor _ _

def markedPrefixWordSize (prices : List Fraction) (threshold : Fraction) (path : List Nat) : Nat :=
  inputBits prices + path.length + binaryWidth threshold.numerator + binaryWidth threshold.denominator + 16

theorem rationalMarkedTarget_fits (prices : List Fraction) (threshold : Fraction) (path : List Nat) :
    threshold.numerator * commonDenominator prices < 2 ^ markedPrefixWordSize prices threshold path := by
  have hh := denominator_mul_lt_bits prices threshold.numerator
  rw [mul_comm] at hh
  exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by unfold markedPrefixWordSize; omega))

theorem rationalMarkedCost_fits (prices : List Fraction) (threshold : Fraction) (path : List Nat)
    (hvalid : ∀ v ∈ path, v < prices.length) :
    pathIntegerCost (scaledList prices) path * threshold.denominator <
      2 ^ markedPrefixWordSize prices threshold path := by
  have hpath := normalizedPathCost_lt prices path hvalid
  have hd := lt_binaryWidth threshold.denominator
  calc
    pathIntegerCost (scaledList prices) path * threshold.denominator ≤
        pathIntegerCost (scaledList prices) path * 2 ^ binaryWidth threshold.denominator :=
      Nat.mul_le_mul_left _ hd.le
    _ < 2 ^ (inputBits prices + path.length + 1) * 2 ^ binaryWidth threshold.denominator :=
      Nat.mul_lt_mul_of_pos_right hpath (by positivity)
    _ = 2 ^ (inputBits prices + path.length + 1 + binaryWidth threshold.denominator) :=
      (pow_add _ _ _).symm
    _ ≤ 2 ^ markedPrefixWordSize prices threshold path :=
      Nat.pow_le_pow_right (by decide) (by unfold markedPrefixWordSize; omega)

end BuyAtBulkTight.Execution.ExactRational
