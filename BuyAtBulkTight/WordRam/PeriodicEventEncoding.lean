import BuyAtBulkTight.WordRam.PeriodicEventBlock

/-! The event construction agrees with the binary-exponent formula, and its
actual rational values have the bounded common-denominator representation. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

private theorem periodIndex_unique (q : ℚ) (positive : 0 < q) (j : ℤ)
    (lower : (2 : ℚ) ^ (13 * j) ≤ q) (upper : q < 8192 * (2 : ℚ) ^ (13 * j)) :
    periodIndex q = j := by
  have bounds := periodBase_bounds q positive
  change (2 : ℚ) ^ (13 * periodIndex q) ≤ q ∧
    q < 8192 * (2 : ℚ) ^ (13 * periodIndex q) at bounds
  apply le_antisymm
  · by_contra later
    have index : j + 1 ≤ periodIndex q := by omega
    have power := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
      (show 13 * (j + 1) ≤ 13 * periodIndex q by omega)
    rw [next_period] at power
    exact (not_lt_of_ge (power.trans bounds.1)) upper
  · by_contra later
    have index : periodIndex q + 1 ≤ j := by omega
    have power := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
      (show 13 * (periodIndex q + 1) ≤ 13 * j by omega)
    rw [next_period] at power
    exact (not_lt_of_ge (power.trans lower)) bounds.2

/-- The five consecutive-index events are precisely events obtained from the
binary exponent of `U / 6^s`, with the corresponding cyclic offset. -/
theorem cycleEvent_eq_eventShift (U : ℚ) (positive : 0 < U) (i : Fin 5) :
    cycleEvent U i = eventShift U (gridOffset (cycleBaseIndex U + i.val)) := by
  let k := cycleBaseIndex U + i.val
  let s := gridOffset k
  let j := k / 5
  have pointPositive := cyclePoint_pos U i.val
  have range := cycleEvent_bounds U positive i
  have lower : cyclePoint U i.val ≤ U := by
    have bound := (le_div_iff₀ pointPositive).mp range.1
    simpa only [one_mul] using bound
  have upper : U < 8192 * cyclePoint U i.val := (div_lt_iff₀ pointPositive).mp range.2
  have offsetPositive : (0 : ℚ) < 6 ^ s.val := by positivity
  have first : (2 : ℚ) ^ (13 * j) ≤ U / (6 : ℚ) ^ s.val := by
    apply (le_div_iff₀ offsetPositive).mpr
    change (2 : ℚ) ^ (13 * j) * 6 ^ s.val ≤ U
    simpa only [cyclePoint, indexedPoint, gridPoint, Dyadic.value, Nat.cast_pow, Nat.cast_ofNat,
      k, s, j, mul_comm] using lower
  have last : U / (6 : ℚ) ^ s.val < 8192 * (2 : ℚ) ^ (13 * j) := by
    apply (div_lt_iff₀ offsetPositive).mpr
    convert upper using 1
    simp only [cyclePoint, indexedPoint, gridPoint, Dyadic.value, Nat.cast_pow, Nat.cast_ofNat, k, s, j]
    ring
  have index : eventIndex U s = j := periodIndex_unique _ (div_pos positive offsetPositive) j first last
  change U / cyclePoint U i.val = U / (gridPoint (eventIndex U s) s).value
  rw [index]
  rfl

def cycleMass (d : Dyadic) (n : ℕ) (i : Fin 5) : Dyadic :=
  let k := cycleBaseIndex ((n : ℚ) / d.value) + i.val
  gridMass d (k / 5) (gridOffset k)

theorem cycleMass_value (d : Dyadic) (n : ℕ) (i : Fin 5) :
    (cycleMass d n i).value = d.value * cyclePoint ((n : ℚ) / d.value) i.val :=
  gridMass_value _ _ _

theorem cycleMass_identity (d : Dyadic) (positive : 0 < d.value) (n : ℕ) (i : Fin 5) :
    cycleEvent ((n : ℚ) / d.value) i * (cycleMass d n i).value = n := by
  rw [cycleMass_value]
  calc
    _ = d.value * (cycleEvent ((n : ℚ) / d.value) i * cyclePoint ((n : ℚ) / d.value) i.val) := by ring
    _ = n := by rw [cycleEvent_identity]; field_simp [positive.ne']

theorem cycleMass_bounds (d : Dyadic) (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n)
    (i : Fin 5) :
    (n : ℚ) / 2 ^ 13 < (cycleMass d n i).value ∧ (cycleMass d n i).value ≤ n := by
  have labelPositive : (0 : ℚ) < n / d.value := div_pos (by exact_mod_cast numerator) positive
  have range := cycleEvent_bounds ((n : ℚ) / d.value) labelPositive i
  have identity := cycleMass_identity d positive n i
  have massPositive : 0 < (cycleMass d n i).value := by
    rw [cycleMass_value]
    exact mul_pos positive (cyclePoint_pos _ _)
  constructor
  · apply (div_lt_iff₀ (by norm_num : (0 : ℚ) < 2 ^ 13)).mpr
    have bound := mul_lt_mul_of_pos_right range.2 massPositive
    rw [identity] at bound
    norm_num at bound ⊢
    nlinarith only [bound]
  · have bound := mul_le_mul_of_nonneg_right range.1 massPositive.le
    rw [one_mul, identity] at bound
    exact bound

theorem cycleMass_encoding (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (i : Fin 5) :
    (cycleMass d n i).value = (massNumerator42 (cycleMass d n i) : ℚ) / 2 ^ 42 ∧
      massNumerator42 (cycleMass d n i) ≤ 7 * n * 2 ^ 42 ∧
      (massNumerator42 (cycleMass d n i)).size ≤ (7 * n).size + 42 := by
  have bounds := cycleMass_bounds d positive n numerator i
  have upper : (cycleMass d n i).value ≤ 7 * n := bounds.2.trans (by
    nlinarith [show (0 : ℚ) ≤ n by positivity])
  rw [cycleMass_value] at bounds upper
  exact gridMass_encoding d bits _ _ n numerator bounds.1 upper

/-- A shift-event fraction uses two bounded integers; the input exponents have
canceled through the actual demand/grid product. -/
theorem cycleEvent_fraction (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (i : Fin 5) :
    0 < massNumerator42 (cycleMass d n i) ∧
      cycleEvent ((n : ℚ) / d.value) i =
        ((n * 2 ^ 42 : ℕ) : ℚ) / massNumerator42 (cycleMass d n i) := by
  have encoding := cycleMass_encoding d bits positive n numerator i
  have lower := (cycleMass_bounds d positive n numerator i).1
  have integerPositive : 0 < massNumerator42 (cycleMass d n i) := by
    by_contra zero
    have equal : massNumerator42 (cycleMass d n i) = 0 := by omega
    rw [encoding.1, equal, Nat.cast_zero, zero_div] at lower
    have nonnegative : (0 : ℚ) ≤ n / 2 ^ 13 := by positivity
    exact (not_lt_of_ge nonnegative) lower
  refine ⟨integerPositive, ?_⟩
  have identity := cycleMass_identity d positive n i
  rw [encoding.1] at identity
  apply (eq_div_iff (by exact_mod_cast integerPositive.ne')).mpr
  push_cast
  have scaled := congrArg (fun q : ℚ => q * 2 ^ 42) identity
  convert scaled using 1 <;> field_simp <;> ring

#print axioms cycleEvent_eq_eventShift
#print axioms cycleEvent_fraction

end BuyAtBulkTight.WordRam
