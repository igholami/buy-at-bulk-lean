import BuyAtBulkTight.Solver.BoundedDyadicCeiling
import BuyAtBulkTight.Solver.SequentialScaling

/-!
# The solver's actual scaled coefficients from short dyadic data

The computational procedure uses only the mantissa product, signed exponent
subtraction, and the guarded ceiling procedure. Its result is identified with
`Sequential.roundedCoefficient`; its deletion test is exactly the paper's
unscaled `A * Z` cutoff. Rental coefficients multiply the rounded demand and
rounded length before scaling.
-/

set_option autoImplicit false
namespace BuyAtBulkTight.Solver.DyadicCoefficient
open BuyAtBulkTight.WordRam
open BuyAtBulkTight.Solver.Sequential

def product (d l : BuyAtBulkTight.WordRam.Dyadic) : BuyAtBulkTight.WordRam.Dyadic :=
  ⟨d.mantissa * l.mantissa, d.exponent + l.exponent⟩

theorem product_value (d l : BuyAtBulkTight.WordRam.Dyadic) : (product d l).value = d.value * l.value := by
  simp only [product, BuyAtBulkTight.WordRam.Dyadic.value, Nat.cast_mul,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

/-- No power of two is expanded until the guarded scalar procedure permits it. -/
def compute (cap Q : ℕ) (d : BuyAtBulkTight.WordRam.Dyadic) (scaleExponent : ℤ) : Option ℕ :=
  BoundedDyadicCeiling.compute cap (Q * d.mantissa) (d.exponent - scaleExponent)

theorem scaled_value (Q : ℕ) (d : BuyAtBulkTight.WordRam.Dyadic) (z : ℤ) :
    BoundedDyadicCeiling.value (Q * d.mantissa) (d.exponent - z) =
      (Q : ℝ) * (d.value : ℝ) / (2 : ℝ) ^ z := by
  simp only [BoundedDyadicCeiling.value, BuyAtBulkTight.WordRam.Dyadic.value, Nat.cast_mul,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem compute_spec (cap Q : ℕ) (d : BuyAtBulkTight.WordRam.Dyadic) (z : ℤ) :
    compute cap Q d z =
      if ⌈(Q : ℝ) * (d.value : ℝ) / (2 : ℝ) ^ z⌉₊ ≤ cap then
        some ⌈(Q : ℝ) * (d.value : ℝ) / (2 : ℝ) ^ z⌉₊ else none := by
  rw [compute, BoundedDyadicCeiling.compute_spec, scaled_value]

theorem cutoff_iff (A Q : ℕ) (hQ : 0 < Q) (d : BuyAtBulkTight.WordRam.Dyadic) (z : ℤ) :
    (Q : ℝ) * (d.value : ℝ) / (2 : ℝ) ^ z ≤ (A * Q : ℕ) ↔
      (d.value : ℝ) ≤ (A : ℝ) * (2 : ℝ) ^ z := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [Nat.cast_mul, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ z)]
  have reorder : (A : ℝ) * Q * 2 ^ z = Q * ((A : ℝ) * 2 ^ z) := by ring
  rw [reorder, mul_le_mul_iff_right₀ hq]

/-- Retention is tested on the original coefficient, before upward rounding. -/
theorem retained_iff (A Q : ℕ) (hQ : 0 < Q) (d : BuyAtBulkTight.WordRam.Dyadic) (z : ℤ) (k : ℕ) :
    compute (A * Q) Q d z = some k ↔
      k = ⌈(Q : ℝ) * (d.value : ℝ) / (2 : ℝ) ^ z⌉₊ ∧
      (d.value : ℝ) ≤ (A : ℝ) * (2 : ℝ) ^ z := by
  rw [compute, BoundedDyadicCeiling.compute_some_iff, scaled_value,
    cutoff_iff A Q hQ d z]

theorem deleted_iff (A Q : ℕ) (hQ : 0 < Q) (d : BuyAtBulkTight.WordRam.Dyadic) (z : ℤ) :
    compute (A * Q) Q d z = none ↔
      (A : ℝ) * (2 : ℝ) ^ z < (d.value : ℝ) := by
  rw [compute, BoundedDyadicCeiling.compute_none_iff, scaled_value]
  exact not_le.symm.trans ((not_congr (cutoff_iff A Q hQ d z)).trans not_le)

/-- The returned integer is the coefficient used by the sequential solver. -/
theorem coefficient_exact {cap Q k : ℕ} {d : BuyAtBulkTight.WordRam.Dyadic} {z : ℤ}
    (returned : compute cap Q d z = some k) :
    (k : ℝ) = roundedCoefficient Q ((2 : ℝ) ^ z) (d.value : ℝ) := by
  have exactValue := ((BoundedDyadicCeiling.compute_some_iff cap
    (Q * d.mantissa) k (d.exponent - z)).mp returned).1
  rw [scaled_value] at exactValue
  exact congrArg (fun n : ℕ => (n : ℝ)) exactValue

theorem coefficient_bounded {cap Q k : ℕ} {d : BuyAtBulkTight.WordRam.Dyadic} {z : ℤ}
    (returned : compute cap Q d z = some k) : k ≤ cap :=
  BoundedDyadicCeiling.output_le returned

/-- The same procedure computes the request-dependent rental coefficient. -/
theorem rental_exact {cap Q k : ℕ} {d l : BuyAtBulkTight.WordRam.Dyadic} {z : ℤ}
    (returned : compute cap Q (product d l) z = some k) :
    (k : ℝ) = roundedCoefficient Q ((2 : ℝ) ^ z)
      ((d.value : ℝ) * (l.value : ℝ)) := by
  have result := coefficient_exact returned
  rw [product_value, Rat.cast_mul] at result
  exact result

theorem product_lt {a b wa wb : ℕ} (ha : a < 2 ^ wa) (hb : b < 2 ^ wb) :
    a * b < 2 ^ (wa + wb) := by
  calc
    _ ≤ 2 ^ wa * b := Nat.mul_le_mul_right _ ha.le
    _ < 2 ^ wa * 2 ^ wb := Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _)
    _ = _ := (pow_add 2 wa wb).symm

theorem scaled_mantissa_lt {d : BuyAtBulkTight.WordRam.Dyadic} {Q w p : ℕ}
    (mantissa : d.mantissa < 2 ^ p) (scale : Q < 2 ^ w) :
    Q * d.mantissa < 2 ^ (w + p) := product_lt scale mantissa

/-- Two 18-bit input mantissas need only 36 bits before the cost scale. -/
theorem rental_mantissa_lt {d l : BuyAtBulkTight.WordRam.Dyadic} {Q w : ℕ}
    (demand : d.mantissa < 2 ^ 18) (length : l.mantissa < 2 ^ 18)
    (scale : Q < 2 ^ w) :
    Q * (product d l).mantissa < 2 ^ (w + 36) :=
  scaled_mantissa_lt (product_lt demand length) scale

end BuyAtBulkTight.Solver.DyadicCoefficient

#print axioms BuyAtBulkTight.Solver.DyadicCoefficient.retained_iff
#print axioms BuyAtBulkTight.Solver.DyadicCoefficient.coefficient_exact
#print axioms BuyAtBulkTight.Solver.DyadicCoefficient.rental_exact
