import BuyAtBulkTight.WordRam.DyadicOrderKey
import BuyAtBulkTight.WordRam.DyadicProduct
import BuyAtBulkTight.WordRam.RawRoundedGraph

/-! Exact short-dyadic buying and request rental coefficients from the
actual raw-input rounder.  The exponent bounds follow from the original
bit strings, and rental products are formed without another rounding. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk
open scoped BigOperators

theorem BinaryRatio.rounded_exponent_abs (q : BinaryRatio) :
    q.rounded.exponent.natAbs ≤ q.bitCount + 57 := by
  have exponent := roundInput_exponent_abs (binaryValue q.numerator) (binaryValue q.denominator)
  have numerator := binaryValue_size_le _ q.numerator_digits
  have denominator := binaryValue_size_le _ q.denominator_digits
  unfold BinaryRatio.rounded BinaryRatio.bitCount
  omega

theorem BinaryRatio.rounded_orderKey_lt (q : BinaryRatio) (inputBits problemSize : ℕ)
    (size : q.bitCount ≤ inputBits) :
    q.rounded.orderKey 36 (paperKeyBias inputBits) < 2 ^ (wordLength inputBits problemSize + 44) := by
  apply paperOrderKey_lt
  · have bound := q.rounded_exponent_abs
    unfold paperKeyBias
    omega
  · exact q.rounded_bits.trans (by decide)

theorem BinaryRatio.product_orderKey_lt (first second : BinaryRatio) (inputBits problemSize : ℕ)
    (firstSize : first.bitCount ≤ inputBits) (secondSize : second.bitCount ≤ inputBits) :
    (first.rounded.product second.rounded).orderKey 36 (paperKeyBias inputBits) <
      2 ^ (wordLength inputBits problemSize + 44) := by
  apply paperOrderKey_lt
  · have bound := first.rounded.product_exponent_le second.rounded
      (first.bitCount + 57) (second.bitCount + 57)
      first.rounded_exponent_abs second.rounded_exponent_abs
    unfold paperKeyBias
    omega
  · exact first.rounded.product_bits second.rounded first.rounded_bits second.rounded_bits

namespace RawGraphInput

theorem coefficient_bitCount {D : GraphData} (data : RawGraphInput D) :
    (∀ a, (data.buying a).bitCount ≤ data.bitCount) ∧
    (∀ a, (data.length a).bitCount ≤ data.bitCount) ∧
    (∀ i, (data.demand i).bitCount ≤ data.bitCount) := by
  constructor
  · intro a
    have single := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) =>
      Nat.zero_le (data.buying b).bitCount) (Finset.mem_univ a)
    exact single.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  constructor
  · intro a
    have single := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) =>
      Nat.zero_le (data.length b).bitCount) (Finset.mem_univ a)
    exact single.trans (Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ _))
  · intro i
    have single := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      Nat.zero_le (data.demand j).bitCount) (Finset.mem_univ i)
    exact single.trans (Nat.le_add_left _ _)

def rentalDyadic {D : GraphData} (data : RawGraphInput D)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) : Dyadic :=
  (data.demand i).rounded.product (data.length a).rounded

theorem rentalDyadic_value {D : GraphData} (data : RawGraphInput D)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (data.rentalDyadic i a).value = (roundRawGraph D data).demand i * (roundRawGraph D data).length a :=
  Dyadic.product_value _ _

theorem rentalDyadic_bits {D : GraphData} (data : RawGraphInput D)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (data.rentalDyadic i a).mantissa.size ≤ 36 :=
  Dyadic.product_bits _ _ (data.demand i).rounded_bits (data.length a).rounded_bits

theorem coefficient_exponents {D : GraphData} (data : RawGraphInput D)
    (inputBits : ℕ) (size : data.bitCount ≤ inputBits) :
    (∀ a, (data.buying a).rounded.exponent.natAbs ≤ paperKeyBias inputBits) ∧
    (∀ i a, (data.rentalDyadic i a).exponent.natAbs ≤ paperKeyBias inputBits) := by
  have bitCounts := data.coefficient_bitCount
  constructor
  · intro a
    have exponent := (data.buying a).rounded_exponent_abs
    have localSize := (bitCounts.1 a).trans size
    unfold paperKeyBias
    omega
  · intro i a
    have first := (data.demand i).rounded_exponent_abs
    have second := (data.length a).rounded_exponent_abs
    have firstSize := (bitCounts.2.2 i).trans size
    have secondSize := (bitCounts.2.1 a).trans size
    have product := Dyadic.product_exponent_le (data.demand i).rounded (data.length a).rounded
      ((data.demand i).bitCount + 57) ((data.length a).bitCount + 57) first second
    unfold rentalDyadic paperKeyBias
    omega

def buyingKey {D : GraphData} (data : RawGraphInput D) (inputBits : ℕ) (a : Fin D.resourceCount) : ℕ :=
  (data.buying a).rounded.orderKey 36 (paperKeyBias inputBits)

def rentalKey {D : GraphData} (data : RawGraphInput D) (inputBits : ℕ)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) : ℕ :=
  (data.rentalDyadic i a).orderKey 36 (paperKeyBias inputBits)

def resourceKey {D : GraphData} (data : RawGraphInput D) (inputBits : ℕ)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) : ℕ :=
  max (data.buyingKey inputBits a) (data.rentalKey inputBits i a)

theorem resourceKey_lt {D : GraphData} (data : RawGraphInput D)
    (inputBits problemSize : ℕ) (size : data.bitCount ≤ inputBits)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    data.resourceKey inputBits i a < 2 ^ (wordLength inputBits problemSize + 44) := by
  have bounds := data.coefficient_exponents inputBits size
  exact max_lt
    (paperOrderKey_lt _ _ _ (bounds.1 a) ((data.buying a).rounded_bits.trans (by decide)))
    (paperOrderKey_lt _ _ _ (bounds.2 i a) (data.rentalDyadic_bits i a))

theorem resourceKey_le_iff {D : GraphData} (data : RawGraphInput D)
    (inputBits : ℕ) (size : data.bitCount ≤ inputBits)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) (threshold : Dyadic)
    (thresholdExponent : threshold.exponent.natAbs ≤ paperKeyBias inputBits)
    (thresholdBits : threshold.mantissa.size ≤ 36) :
    data.resourceKey inputBits i a ≤ threshold.orderKey 36 (paperKeyBias inputBits) ↔
      max ((roundRawGraph D data).buying a)
        ((roundRawGraph D data).demand i * (roundRawGraph D data).length a) ≤ threshold.value := by
  have bounds := data.coefficient_exponents inputBits size
  rw [resourceKey, max_le_iff, buyingKey, rentalKey,
    Dyadic.orderKey_le_iff _ _ _ _ (bounds.1 a) thresholdExponent
      ((data.buying a).rounded_bits.trans (by decide)) thresholdBits,
    Dyadic.orderKey_le_iff _ _ _ _ (bounds.2 i a) thresholdExponent
      (data.rentalDyadic_bits i a) thresholdBits,
    rentalDyadic_value, max_le_iff]
  rfl

end RawGraphInput

#print axioms RawGraphInput.coefficient_exponents
#print axioms RawGraphInput.resourceKey_le_iff
#print axioms RawGraphInput.resourceKey_lt

end BuyAtBulkTight.WordRam
