import BuyAtBulkTight.WordRam.RawRentalLabels
import BuyAtBulkTight.Solver.BoundedDyadicCeiling

/-! The guarded dyadic constructor applied to the actual raw-input coefficients.
The cutoff is the paper's `A * Q`, and deletion is characterized by the original
scaled threshold `A * Z`; no bounded-coefficient conclusion is assumed. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam.RawLabels
open BuyAtBulk
open BuyAtBulkTight.Solver

theorem dyadic_realValue (d : Dyadic) :
    BoundedDyadicCeiling.value d.mantissa d.exponent = (d.value : ℝ) := by
  unfold BoundedDyadicCeiling.value Dyadic.value
  push_cast
  rfl

private theorem scaled_le_cap_iff (coefficient : ℚ) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) :
    (Q : ℚ) * coefficient / 2 ^ z ≤ (A * Q : ℕ) ↔ coefficient ≤ (A : ℚ) * 2 ^ z := by
  have scale : (0 : ℚ) < 2 ^ z := zpow_pos (by norm_num) _
  have factor : (0 : ℚ) < Q := by exact_mod_cast positive
  rw [div_le_iff₀ scale]
  push_cast
  constructor <;> intro bound <;> nlinarith

def boundedBuyingCode (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (a : Fin I.resourceCount) : Option ℕ :=
  let d := scaledBuying I data Q z a
  BoundedDyadicCeiling.compute (A * Q) d.mantissa d.exponent

def boundedRentalCode (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) : Option ℕ :=
  let d := scaledRental I data Q z i a
  BoundedDyadicCeiling.compute (A * Q) d.mantissa d.exponent

theorem boundedBuyingCode_spec (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) (a : Fin I.resourceCount) :
    boundedBuyingCode I data A Q z a =
      if (roundRawInstance I data).buying a ≤ (A : ℚ) * 2 ^ z then
        some (integerBuying I data Q ((2 : ℚ) ^ z) a) else none := by
  have retained : integerBuying I data Q ((2 : ℚ) ^ z) a ≤ A * Q ↔
      (roundRawInstance I data).buying a ≤ (A : ℚ) * 2 ^ z := by
    unfold integerBuying
    rw [Nat.ceil_le]
    exact scaled_le_cap_iff _ A Q z positive
  unfold boundedBuyingCode
  rw [BoundedDyadicCeiling.compute_spec, dyadic_realValue, ← integerBuying_scaledCeil]
  simp only [retained]

theorem boundedRentalCode_spec (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    boundedRentalCode I data A Q z i a =
      if (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * 2 ^ z then
        some (integerRental I data Q ((2 : ℚ) ^ z) i a) else none := by
  have retained : integerRental I data Q ((2 : ℚ) ^ z) i a ≤ A * Q ↔
      (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * 2 ^ z := by
    unfold integerRental
    rw [Nat.ceil_le]
    exact scaled_le_cap_iff _ A Q z positive
  unfold boundedRentalCode
  rw [BoundedDyadicCeiling.compute_spec, dyadic_realValue, ← integerRental_scaledCeil]
  simp only [retained]

theorem boundedBuyingCode_none_iff (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) (a : Fin I.resourceCount) :
    boundedBuyingCode I data A Q z a = none ↔ (A : ℚ) * 2 ^ z < (roundRawInstance I data).buying a := by
  rw [boundedBuyingCode_spec I data A Q z positive a]
  split_ifs <;> simp_all

theorem boundedRentalCode_none_iff (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    boundedRentalCode I data A Q z i a = none ↔
      (A : ℚ) * 2 ^ z < (roundRawInstance I data).demand i * (roundRawInstance I data).length a := by
  rw [boundedRentalCode_spec I data A Q z positive i a]
  split_ifs <;> simp_all

theorem boundedBuyingCode_some_iff (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) (a : Fin I.resourceCount) (k : ℕ) :
    boundedBuyingCode I data A Q z a = some k ↔
      (roundRawInstance I data).buying a ≤ (A : ℚ) * 2 ^ z ∧
        k = integerBuying I data Q ((2 : ℚ) ^ z) a := by
  rw [boundedBuyingCode_spec I data A Q z positive a]
  split_ifs <;> simp_all [eq_comm]

theorem boundedRentalCode_some_iff (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) (i : Fin I.requestCount) (a : Fin I.resourceCount) (k : ℕ) :
    boundedRentalCode I data A Q z i a = some k ↔
      (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * 2 ^ z ∧
        k = integerRental I data Q ((2 : ℚ) ^ z) i a := by
  rw [boundedRentalCode_spec I data A Q z positive i a]
  split_ifs <;> simp_all [eq_comm]

theorem boundedBuyingCode_le (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (a : Fin I.resourceCount) {k : ℕ} (returned : boundedBuyingCode I data A Q z a = some k) :
    k ≤ A * Q := BoundedDyadicCeiling.output_le returned

theorem boundedRentalCode_le (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) {k : ℕ}
    (returned : boundedRentalCode I data A Q z i a = some k) :
    k ≤ A * Q := BoundedDyadicCeiling.output_le returned

#print axioms boundedBuyingCode_spec
#print axioms boundedRentalCode_spec
#print axioms boundedRentalCode_none_iff

end BuyAtBulkTight.WordRam.RawLabels
