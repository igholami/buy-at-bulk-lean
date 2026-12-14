import BuyAtBulkTight.WordRam.RawRoundedGraph
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Integer labels and the common length metric

These labels use the actual raw-binary rounded demand and length arrays,
without another rounding operation.  Their integer
numerators are sums of the upward-rounded rental coefficients.  The decoded
label bounds every resource subset of its path, so it also bounds a witness
prefix when a different request uses that prefix.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam.RawLabels
open BuyAtBulk
open scoped BigOperators

def commonLength (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ) (a : Fin I.resourceCount) : ℚ :=
  (Q : ℚ) * (roundRawInstance I data).length a / Z

def integerBuying (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ) (a : Fin I.resourceCount) : ℕ :=
  ⌈(Q : ℚ) * (roundRawInstance I data).buying a / Z⌉₊

def integerRental (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) : ℕ :=
  ⌈(Q : ℚ) * ((roundRawInstance I data).demand i * (roundRawInstance I data).length a) / Z⌉₊

def pathNumerator (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) : ℕ :=
  ∑ a ∈ I.uses p, integerRental I data Q Z i a

def pathLabel (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) : ℚ :=
  pathNumerator I data Q Z i p / (roundRawInstance I data).demand i

theorem commonLength_nonneg (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ) (positive : 0 < Z)
    (a : Fin I.resourceCount) : 0 ≤ commonLength I data Q Z a :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) ((roundRawInstance I data).length_nonneg a)) positive.le

theorem integerRental_dominates (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    (roundRawInstance I data).demand i * commonLength I data Q Z a ≤ integerRental I data Q Z i a := by
  calc
    _ = (Q : ℚ) * ((roundRawInstance I data).demand i * (roundRawInstance I data).length a) / Z := by
      unfold commonLength
      ring
    _ ≤ _ := Nat.le_ceil _

theorem integerRental_le (I : Instance) (data : RawInstanceInput I) (Q A : ℕ) (Z : ℚ) (positive : 0 < Z)
    (i : Fin I.requestCount) (a : Fin I.resourceCount)
    (retained : (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * Z) :
    integerRental I data Q Z i a ≤ A * Q := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ positive).mpr
  calc
    _ ≤ (Q : ℚ) * ((A : ℚ) * Z) := mul_le_mul_of_nonneg_left retained (Nat.cast_nonneg Q)
    _ = _ := by push_cast; ring

/-- The bound follows from the deletion threshold on each actual path resource. -/
theorem pathNumerator_le (I : Instance) (data : RawInstanceInput I) (Q A : ℕ) (Z : ℚ) (positive : 0 < Z)
    (i : Fin I.requestCount) (p : Fin I.pathCount)
    (retained : ∀ a ∈ I.uses p,
      (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * Z) :
    pathNumerator I data Q Z i p ≤ I.resourceCount * (A * Q) := by
  calc
    _ ≤ ∑ _a ∈ I.uses p, A * Q :=
      Finset.sum_le_sum fun a ha => integerRental_le I data Q A Z positive i a (retained a ha)
    _ = (I.uses p).card * (A * Q) := by simp
    _ ≤ I.resourceCount * (A * Q) := by
      apply Nat.mul_le_mul_right
      simpa using Finset.card_le_card (Finset.subset_univ (I.uses p))

theorem pathLabel_nonneg (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) : 0 ≤ pathLabel I data Q Z i p :=
  div_nonneg (Nat.cast_nonneg _) ((roundRawInstance I data).demand_pos i).le

theorem pathLabel_dominates (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) :
    (∑ a ∈ I.uses p, commonLength I data Q Z a) ≤ pathLabel I data Q Z i p := by
  apply (le_div_iff₀ ((roundRawInstance I data).demand_pos i)).mpr
  rw [mul_comm, Finset.mul_sum]
  have bound := Finset.sum_le_sum fun a (_ : a ∈ I.uses p) => integerRental_dominates I data Q Z i a
  simpa only [pathNumerator, Nat.cast_sum] using bound

/-- A witness prefix keeps its common metric bound under a request change. -/
theorem pathLabel_dominates_prefix (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ) (positive : 0 < Z)
    (i : Fin I.requestCount) (p : Fin I.pathCount) (initialResources : Finset (Fin I.resourceCount))
    (contained : initialResources ⊆ I.uses p) :
    (∑ a ∈ initialResources, commonLength I data Q Z a) ≤ pathLabel I data Q Z i p := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg contained
    (fun a _ _ => commonLength_nonneg I data Q Z positive a)).trans (pathLabel_dominates I data Q Z i p)

@[simp] theorem demand_mul_pathLabel (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) :
    (roundRawInstance I data).demand i * pathLabel I data Q Z i p = pathNumerator I data Q Z i p := by
  unfold pathLabel
  exact mul_div_cancel₀ _ (ne_of_gt ((roundRawInstance I data).demand_pos i))

theorem labeled_fractionalRental (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (f : I.FractionalSolution) (i : Fin I.requestCount) :
    (roundRawInstance I data).demand i * (∑ p, pathLabel I data Q Z i p * f.flow i p) =
      ∑ p, (pathNumerator I data Q Z i p : ℚ) * f.flow i p := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_assoc, demand_mul_pathLabel]

/-- The integer-scaled path objective, with common-denominator flow masses. -/
def integerObjective (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ) (f : I.FractionalSolution) : ℚ :=
  (∑ a, (integerBuying I data Q Z a : ℚ) * f.opening a) +
    ∑ i, ∑ p, (pathNumerator I data Q Z i p : ℚ) * f.flow i p

theorem labeled_objective_eq (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ) (f : I.FractionalSolution) :
    (∑ a, (integerBuying I data Q Z a : ℚ) * f.opening a) +
      (∑ i, (roundRawInstance I data).demand i * ∑ p, pathLabel I data Q Z i p * f.flow i p) =
        integerObjective I data Q Z f := by
  unfold integerObjective
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact labeled_fractionalRental I data Q Z f i

open BuyAtBulk.EdgeOnlyGap

/-- The same label identity applies directly to the real-valued sequential
output; no rationality assumption is added to its flow coordinates. -/
theorem labeled_realRental (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (f : RealFractionalSolution I) (i : Fin I.requestCount) :
    ((roundRawInstance I data).demand i : ℝ) *
        (∑ p, (pathLabel I data Q Z i p : ℝ) * f.2 i p) =
      ∑ p, (pathNumerator I data Q Z i p : ℝ) * f.2 i p := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have identity : ((roundRawInstance I data).demand i : ℝ) *
      (pathLabel I data Q Z i p : ℝ) = (pathNumerator I data Q Z i p : ℝ) := by
    exact_mod_cast demand_mul_pathLabel I data Q Z i p
  rw [← mul_assoc, identity]

def integerRealObjective (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (f : RealFractionalSolution I) : ℝ :=
  (∑ a, (integerBuying I data Q Z a : ℝ) * f.1 a) +
    ∑ i, ∑ p, (pathNumerator I data Q Z i p : ℝ) * f.2 i p

theorem labeled_realObjective_eq (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (f : RealFractionalSolution I) :
    (∑ a, (integerBuying I data Q Z a : ℝ) * f.1 a) +
      (∑ i, ((roundRawInstance I data).demand i : ℝ) *
        ∑ p, (pathLabel I data Q Z i p : ℝ) * f.2 i p) = integerRealObjective I data Q Z f := by
  unfold integerRealObjective
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact labeled_realRental I data Q Z f i

/-- These dyadic fields are formed directly from the returned eighteen-bit
input mantissas and their encoded signed exponents. -/
def scaledBuying (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (z : ℤ)
    (a : Fin I.resourceCount) : Dyadic :=
  ⟨Q * (data.buying a).rounded.mantissa, (data.buying a).rounded.exponent - z⟩

def scaledRental (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (z : ℤ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) : Dyadic :=
  ⟨Q * (data.demand i).rounded.mantissa * (data.length a).rounded.mantissa,
    (data.demand i).rounded.exponent + (data.length a).rounded.exponent - z⟩

theorem scaledBuying_value (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (z : ℤ)
    (a : Fin I.resourceCount) :
    (scaledBuying I data Q z a).value = (Q : ℚ) * (roundRawInstance I data).buying a / 2 ^ z := by
  simp only [scaledBuying, roundRawInstance, Dyadic.value, Nat.cast_mul,
    zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

theorem scaledRental_value (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (z : ℤ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    (scaledRental I data Q z i a).value =
      (Q : ℚ) * ((roundRawInstance I data).demand i * (roundRawInstance I data).length a) / 2 ^ z := by
  simp only [scaledRental, roundRawInstance, Dyadic.value, Nat.cast_mul,
    zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

theorem scaledBuying_mantissa_le (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (z : ℤ)
    (a : Fin I.resourceCount) : (scaledBuying I data Q z a).mantissa ≤ Q * 2 ^ 18 :=
  Nat.mul_le_mul_left Q (Nat.size_le.mp (data.buying a).rounded_bits).le

theorem scaledRental_mantissa_le (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (z : ℤ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    (scaledRental I data Q z i a).mantissa ≤ Q * 2 ^ 36 := by
  have first := (Nat.size_le.mp (data.demand i).rounded_bits).le
  have second := (Nat.size_le.mp (data.length a).rounded_bits).le
  calc
    _ ≤ Q * 2 ^ 18 * 2 ^ 18 := Nat.mul_le_mul (Nat.mul_le_mul_left Q first) second
    _ = _ := by ring

theorem natCeil_ratCast (q : ℚ) : ⌈(q : ℝ)⌉₊ = ⌈q⌉₊ := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil q
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil (q : ℝ)

/-- The coefficient fed to a guarded dyadic ceiling is exactly the label
coefficient, not a rounded-again surrogate. -/
theorem integerBuying_scaledCeil (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (z : ℤ)
    (a : Fin I.resourceCount) :
    integerBuying I data Q ((2 : ℚ) ^ z) a = ⌈((scaledBuying I data Q z a).value : ℝ)⌉₊ := by
  rw [natCeil_ratCast, scaledBuying_value]
  rfl

theorem integerRental_scaledCeil (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (z : ℤ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    integerRental I data Q ((2 : ℚ) ^ z) i a = ⌈((scaledRental I data Q z i a).value : ℝ)⌉₊ := by
  rw [natCeil_ratCast, scaledRental_value]
  rfl

#print axioms pathNumerator_le
#print axioms pathLabel_dominates_prefix
#print axioms labeled_objective_eq
#print axioms labeled_realObjective_eq
#print axioms integerRental_scaledCeil

end BuyAtBulkTight.WordRam.RawLabels
