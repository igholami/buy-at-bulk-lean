import BuyAtBulkTight.Solver.SequentialExecution
import BuyAtBulkTight.Solver.SequentialParameters
import Mathlib.Algebra.Order.Floor.Div

/-!
# Exact integer arithmetic for the sequential grid updates

The implementation functions below use only natural addition, subtraction,
multiplication, division, and a zero test. Their correctness is proved against
the actual real-valued `update` and `discount`. The update preserves the
opening bound only under the algorithm's saturation rule. These arithmetic
identities and size bounds make no running-time claim for the flow oracle.
-/
set_option autoImplicit false

namespace BuyAtBulkTight.Solver.Sequential
namespace IntegerUpdates

/-- Total natural ceiling division. The zero-denominator case is total as
well; correctness as a rational ceiling is used only for positive divisors. -/
def ceilDiv (numerator denominator : ℕ) : ℕ :=
  (numerator + denominator - 1) / denominator

/-- One coordinate update, including the unchanged zero-buying branch. -/
def updateNumerator (K a beta p : ℕ) : ℕ :=
  if beta = 0 then a else ceilDiv (a * (K * beta + p)) (K * beta)

/-- One discount of a grid numerator, with upward rounding. -/
def discountNumerator (K a : ℕ) : ℕ := ceilDiv (a * (K - 1)) K

/-- Signed oracle coefficients are converted to their natural representation.
The exactness theorem requires their proved nonnegativity. -/
def updateNumeratorInt (K a : ℕ) (beta p : ℤ) : ℕ :=
  updateNumerator K a beta.toNat p.toNat

theorem ceilDiv_le_iff {n d k : ℕ} (hd : 0 < d) :
    ceilDiv n d ≤ k ↔ n ≤ d * k :=
  ceilDiv_le_iff_le_mul hd

theorem le_mul_ceilDiv (n : ℕ) {d : ℕ} (hd : 0 < d) :
    n ≤ d * ceilDiv n d := (ceilDiv_le_iff hd).mp (le_refl _)

theorem ceilDiv_mul (a : ℕ) {d : ℕ} (hd : 0 < d) : ceilDiv (a * d) d = a := by
  apply le_antisymm
  · exact (ceilDiv_le_iff hd).mpr (by rw [Nat.mul_comm])
  · apply le_of_mul_le_mul_left _ hd
    simpa only [Nat.mul_comm] using le_mul_ceilDiv (a * d) hd

theorem ceilDiv_eq_natCeil (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ceilDiv n d = ⌈(n : ℝ) / d⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ceilDiv_le_iff hd, Nat.ceil_le, div_le_iff₀ hdR]
  simpa only [Nat.cast_mul, mul_comm] using
    (Nat.cast_le (α := ℝ) : (n : ℝ) ≤ (d * k : ℕ) ↔ n ≤ d * k).symm

@[simp] theorem updateNumerator_zero_buying (K a p : ℕ) :
    updateNumerator K a 0 p = a := by simp [updateNumerator]

theorem updateNumerator_zero_price {K : ℕ} (hK : 0 < K) (a beta : ℕ) :
    updateNumerator K a beta 0 = a := by
  by_cases zero : beta = 0
  · simp [updateNumerator, zero]
  · simp only [updateNumerator, ite_eq_right zero, Nat.add_zero]
    exact ceilDiv_mul a (Nat.mul_pos hK (Nat.pos_of_ne_zero zero))

/-- The positive-buying formula does not need an opening bound or a
saturation premise: it is an exact arithmetic identity on every grid value. -/
theorem update_positive_exact {M K beta : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hbeta : 0 < beta) (a p : ℕ) :
    update M (1 / (K : ℝ)) ((a : ℝ) / M) ((p : ℝ) / beta) =
      (ceilDiv (a * (K * beta + p)) (K * beta) : ℝ) / M := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hb : (beta : ℝ) ≠ 0 := by exact_mod_cast hbeta.ne'
  have algebra : (M : ℝ) * ((a : ℝ) / M * (1 + 1 / (K : ℝ) * ((p : ℝ) / beta))) =
      ((a * (K * beta + p) : ℕ) : ℝ) / (K * beta : ℕ) := by
    push_cast
    field_simp [hm, hk, hb]
  unfold update gridRound
  rw [algebra, ← ceilDiv_eq_natCeil _ (Nat.mul_pos hK hbeta)]

/-- Exact implementation, including zero buying. No division by a positive
real is performed by `updateNumerator`; it operates solely on natural inputs. -/
theorem update_exact {M K : ℕ} (hM : 0 < M) (hK : 0 < K) (a beta p : ℕ) :
    update M (1 / (K : ℝ)) ((a : ℝ) / M) ((p : ℝ) / beta) =
      (updateNumerator K a beta p : ℝ) / M := by
  by_cases zero : beta = 0
  · subst beta
    simpa only [Nat.cast_zero, div_zero, update, mul_zero, add_zero, mul_one,
      updateNumerator_zero_buying] using gridRound_eq hM (show OnGrid M ((a : ℝ) / M) from ⟨a, rfl⟩)
  · rw [updateNumerator, ite_eq_right zero]
    exact update_positive_exact hM hK (Nat.pos_of_ne_zero zero) a p

theorem discount_exact {M K : ℕ} (hM : 0 < M) (hK : 0 < K) (a : ℕ) :
    discount M (1 / (K : ℝ)) ((a : ℝ) / M) =
      (discountNumerator K a : ℝ) / M := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have algebra : (M : ℝ) * ((1 - 1 / (K : ℝ)) * ((a : ℝ) / M)) =
      ((a * (K - 1) : ℕ) : ℝ) / K := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    field_simp [hm, hk]
  unfold discount gridRound discountNumerator
  rw [algebra, ← ceilDiv_eq_natCeil _ hK]

theorem update_int_exact {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (a : ℕ) (beta p : ℤ) (hbeta : 0 ≤ beta) (hp : 0 ≤ p) :
    update M (1 / (K : ℝ)) ((a : ℝ) / M) ((p : ℝ) / beta) =
      (updateNumeratorInt K a beta p : ℝ) / M := by
  have betaCast : (beta.toNat : ℝ) = (beta : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hbeta
  have priceCast : (p.toNat : ℝ) = (p : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hp
  simpa only [updateNumeratorInt, betaCast, priceCast] using
    update_exact hM hK a beta.toNat p.toNat

/-- Preservation of the original sharp cap uses both that cap for the input
and the actual saturation rule. The looser bound `a ≤ 2*M` is not substituted
for the sharp-cap hypothesis. -/
theorem update_cap_exact {M K a beta p : ℕ} (hM : 0 < M) (hK : 0 < K)
    (initialCap : (a : ℝ) / M ≤ 1 + 1 / (K : ℝ) + spacing M)
    (price : p ≤ beta) (saturated : M ≤ a → p = 0) :
    (updateNumerator K a beta p : ℝ) / M ≤ 1 + 1 / (K : ℝ) + spacing M := by
  rw [← update_exact hM hK]
  apply update_cap hM (by positivity) (by positivity) ⟨a, rfl⟩ initialCap
  · exact normalize_nonneg (by positivity) (by positivity)
  · exact normalize_le_one (by positivity) (by exact_mod_cast price)
  · intro large
    have hm : (0 : ℝ) < M := by exact_mod_cast hM
    have units : M ≤ a := by
      have realUnits := (le_div_iff₀ hm).mp large
      simpa only [one_mul, Nat.cast_le] using realUnits
    rw [saturated units, Nat.cast_zero, zero_div]

theorem updateNumerator_ge {K : ℕ} (hK : 0 < K) (a beta p : ℕ) :
    a ≤ updateNumerator K a beta p := by
  by_cases zero : beta = 0
  · simp [updateNumerator, zero]
  · rw [updateNumerator, ite_eq_right zero]
    have hd := Nat.mul_pos hK (Nat.pos_of_ne_zero zero)
    apply le_of_mul_le_mul_left _ hd
    calc
      K * beta * a ≤ a * (K * beta + p) := by nlinarith
      _ ≤ _ := le_mul_ceilDiv _ hd

theorem updateNumerator_le_twice {K a beta p : ℕ} (hK : 0 < K) (hp : p ≤ beta) :
    updateNumerator K a beta p ≤ 2 * a := by
  by_cases zero : beta = 0
  · simp only [updateNumerator, ite_eq_left zero]
    omega
  · rw [updateNumerator, ite_eq_right zero]
    apply (ceilDiv_le_iff (Nat.mul_pos hK (Nat.pos_of_ne_zero zero))).mpr
    have upper : p ≤ K * beta := hp.trans (by
      calc
        beta = 1 * beta := by simp
        _ ≤ K * beta := Nat.mul_le_mul_right beta (by omega))
    calc
      a * (K * beta + p) ≤ a * (K * beta + K * beta) :=
        Nat.mul_le_mul_left a (Nat.add_le_add_left upper _)
      _ = K * beta * (2 * a) := by ring

/-- The genuine saturation rule is required here. An arbitrary grid opening
at most two need not remain at most two under an unsaturated update. -/
theorem updateNumerator_bounds {M K a beta p : ℕ} (hK : 0 < K)
    (positive : 1 ≤ a) (bounded : a ≤ 2 * M) (price : p ≤ beta)
    (saturated : M ≤ a → p = 0) :
    1 ≤ updateNumerator K a beta p ∧ updateNumerator K a beta p ≤ 2 * M := by
  refine ⟨positive.trans (updateNumerator_ge hK a beta p), ?_⟩
  by_cases large : M ≤ a
  · rw [saturated large, updateNumerator_zero_price hK]
    exact bounded
  · exact (updateNumerator_le_twice hK price).trans
      (Nat.mul_le_mul_left 2 (by omega : a ≤ M))

theorem discountNumerator_le {K : ℕ} (hK : 0 < K) (a : ℕ) :
    discountNumerator K a ≤ a := by
  apply (ceilDiv_le_iff hK).mpr
  calc
    a * (K - 1) ≤ a * K := Nat.mul_le_mul_left a (Nat.sub_le _ _)
    _ = K * a := Nat.mul_comm _ _

theorem discountNumerator_pos {K a : ℕ} (hK : 2 ≤ K) (ha : 1 ≤ a) :
    1 ≤ discountNumerator K a := by
  have product : 0 < a * (K - 1) := Nat.mul_pos (by omega) (by omega)
  have cover := le_mul_ceilDiv (a * (K - 1)) (show 0 < K by omega)
  change a * (K - 1) ≤ K * discountNumerator K a at cover
  by_contra not_positive
  have zero : discountNumerator K a = 0 := by omega
  rw [zero, Nat.mul_zero] at cover
  omega

theorem discountNumerator_bounds {M K a : ℕ} (hK : 2 ≤ K)
    (positive : 1 ≤ a) (bounded : a ≤ 2 * M) :
    1 ≤ discountNumerator K a ∧ discountNumerator K a ≤ 2 * M :=
  ⟨discountNumerator_pos hK positive, (discountNumerator_le (by omega) a).trans bounded⟩

theorem update_intermediate_bounds {M K a beta p : ℕ} (bounded : a ≤ 2 * M)
    (price : p ≤ beta) :
    K * beta + p ≤ (K + 1) * beta ∧
    a * (K * beta + p) ≤ 2 * M * (K + 1) * beta ∧
    a * (K * beta + p) + K * beta ≤ (2 * M * (K + 1) + K) * beta ∧
    a * (K * beta + p) + K * beta - 1 ≤ (2 * M * (K + 1) + K) * beta := by
  have factor : K * beta + p ≤ (K + 1) * beta := by nlinarith
  have numerator : a * (K * beta + p) ≤ 2 * M * (K + 1) * beta := by
    calc
      _ ≤ (2 * M) * ((K + 1) * beta) := Nat.mul_le_mul bounded factor
      _ = _ := by ring
  have dividend : a * (K * beta + p) + K * beta ≤ (2 * M * (K + 1) + K) * beta := by
    calc
      _ ≤ 2 * M * (K + 1) * beta + K * beta := Nat.add_le_add_right numerator _
      _ = _ := by ring
  exact ⟨factor, numerator, dividend, (Nat.sub_le _ _).trans dividend⟩

theorem discount_intermediate_bounds {M K a : ℕ} (bounded : a ≤ 2 * M) :
    a * (K - 1) ≤ 2 * M * K ∧
    a * (K - 1) + K ≤ (2 * M + 1) * K ∧
    a * (K - 1) + K - 1 ≤ (2 * M + 1) * K := by
  have numerator : a * (K - 1) ≤ 2 * M * K := Nat.mul_le_mul bounded (Nat.sub_le _ _)
  have dividend : a * (K - 1) + K ≤ (2 * M + 1) * K := by
    calc
      _ ≤ 2 * M * K + K := Nat.add_le_add_right numerator _
      _ = _ := by ring
  exact ⟨numerator, dividend, (Nat.sub_le _ _).trans dividend⟩

#print axioms update_exact
#print axioms discount_exact
#print axioms updateNumerator_bounds
#print axioms update_intermediate_bounds

end IntegerUpdates

namespace GridOpening
variable {R : Type} (c : Parameters) (x : GridOpening R c)

theorem numerator_bounds (v : R) (a : ℕ) (value : x.value v = (a : ℝ) / c.denominator) :
    1 ≤ a ∧ a ≤ 2 * c.denominator := by
  have hm : (0 : ℝ) < c.denominator := by exact_mod_cast c.positive
  constructor
  · have lower : (1 : ℝ) / c.denominator ≤ (a : ℝ) / c.denominator := by
      simpa only [spacing, value] using x.lower v
    have realLower := (div_le_div_iff_of_pos_right hm).mp lower
    exact_mod_cast realLower
  · have upper : (a : ℝ) / c.denominator ≤ 2 := by
      simpa only [value] using (x.bounded c v).2
    have realUpper := (div_le_iff₀ hm).mp upper
    exact_mod_cast realUpper

/-- Every actual maintained coordinate has a bounded natural numerator. -/
theorem exists_numerator (v : R) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 2 * c.denominator ∧ x.value v = (a : ℝ) / c.denominator := by
  obtain ⟨a, value⟩ := x.grid v
  obtain ⟨positive, bounded⟩ := x.numerator_bounds c v a value
  exact ⟨a, positive, bounded, value⟩

theorem discounted_integer_value {K : ℕ} (hK : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (v : R) (a : ℕ) (value : x.value v = (a : ℝ) / c.denominator) :
    (x.discounted c).value v = (IntegerUpdates.discountNumerator K a : ℝ) / c.denominator := by
  change discount c.denominator c.eta (x.value v) = _
  rw [eta, value]
  exact IntegerUpdates.discount_exact c.positive hK a

end GridOpening

namespace ResourceSystem
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  (S : ResourceSystem R h P) (c : Parameters)

/-- The stored-response transition performs exactly the natural update on
each represented coordinate, using the very same oracle prices. -/
theorem advance_integer_value {K : ℕ} (hK : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening R c) (answer : S.ExcessResponse i x.value)
    (v : R) (a beta p : ℕ) (opening : x.value v = (a : ℝ) / c.denominator)
    (buying : S.buying v = (beta : ℝ)) (price : answer.price v = (p : ℝ)) :
    (S.advance c i x answer).value v =
      (IntegerUpdates.updateNumerator K a beta p : ℝ) / c.denominator := by
  change update c.denominator c.eta (x.value v) (answer.price v / S.buying v) = _
  rw [eta, opening, buying, price]
  exact IntegerUpdates.update_exact c.positive hK a beta p

/-- The oracle's saturation theorem supplies the hypothesis required for the
integer opening bound; it is not an extra promise by an implementation. -/
theorem advance_integer_bounds {K : ℕ} (hK : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening R c) (answer : S.ExcessResponse i x.value)
    (v : R) (a beta p : ℕ) (opening : x.value v = (a : ℝ) / c.denominator)
    (buying : S.buying v = (beta : ℝ)) (price : answer.price v = (p : ℝ)) :
    1 ≤ IntegerUpdates.updateNumerator K a beta p ∧
      IntegerUpdates.updateNumerator K a beta p ≤ 2 * c.denominator ∧
      (IntegerUpdates.updateNumerator K a beta p : ℝ) / c.denominator ≤
        1 + 1 / (K : ℝ) + spacing c.denominator := by
  obtain ⟨positive, bounded⟩ := x.numerator_bounds c v a opening
  have priceBound : p ≤ beta := by
    have realBound := answer.price_le v
    rw [price, buying] at realBound
    exact_mod_cast realBound
  have saturated : c.denominator ≤ a → p = 0 := by
    intro large
    have hm : (0 : ℝ) < c.denominator := by exact_mod_cast c.positive
    have largeOpening : 1 ≤ x.value v := by
      rw [opening]
      apply (le_div_iff₀ hm).mpr
      simpa only [one_mul, Nat.cast_le] using large
    have zero : (p : ℝ) = 0 := price.symm.trans (answer.saturated_zero v largeOpening)
    exact_mod_cast zero
  obtain ⟨positiveNext, boundedNext⟩ :=
    IntegerUpdates.updateNumerator_bounds hK positive bounded priceBound saturated
  refine ⟨positiveNext, boundedNext, ?_⟩
  apply IntegerUpdates.update_cap_exact c.positive hK _ priceBound saturated
  simpa only [opening, eta] using x.upper v

end ResourceSystem

namespace IntegerUpdates

/-- Instantiate the identity with the denominator and step size actually
chosen by Algorithm 4: `M = r*h^2*K^2` and `eta = 1/K`. -/
theorem concrete_update_exact (r h K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (a beta p : ℕ) :
    update (parameters r h K hr hh hK).denominator (parameters r h K hr hh hK).eta
      ((a : ℝ) / denominator r h K) ((p : ℝ) / beta) =
      (updateNumerator K a beta p : ℝ) / denominator r h K :=
  update_exact (denominator_pos hr hh (by omega)) (by omega) a beta p

theorem concrete_discount_exact (r h K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (a : ℕ) :
    discount (parameters r h K hr hh hK).denominator (parameters r h K hr hh hK).eta
      ((a : ℝ) / denominator r h K) =
      (discountNumerator K a : ℝ) / denominator r h K :=
  discount_exact (denominator_pos hr hh (by omega)) (by omega) a

#print axioms update_int_exact
#print axioms update_cap_exact
#print axioms concrete_update_exact
#print axioms ResourceSystem.advance_integer_value
#print axioms ResourceSystem.advance_integer_bounds

end IntegerUpdates
end BuyAtBulkTight.Solver.Sequential
