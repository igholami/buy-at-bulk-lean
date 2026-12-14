import BuyAtBulkTight.WordRam.RoundedInstance

/-!
# Integer labels and the common length metric

These labels use the actual rounded demand and length arrays.  Their integer
numerators are sums of the upward-rounded rental coefficients.  The decoded
label bounds every resource subset of its path, so it also bounds a witness
prefix when a different request uses that prefix.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk
open scoped BigOperators

def commonLength (I : Instance) (Q : ℕ) (Z : ℚ) (a : Fin I.resourceCount) : ℚ :=
  (Q : ℚ) * (roundInstance I).length a / Z

def integerBuying (I : Instance) (Q : ℕ) (Z : ℚ) (a : Fin I.resourceCount) : ℕ :=
  ⌈(Q : ℚ) * (roundInstance I).buying a / Z⌉₊

def integerRental (I : Instance) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) : ℕ :=
  ⌈(Q : ℚ) * ((roundInstance I).demand i * (roundInstance I).length a) / Z⌉₊

def pathNumerator (I : Instance) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) : ℕ :=
  ∑ a ∈ I.uses p, integerRental I Q Z i a

def pathLabel (I : Instance) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) : ℚ :=
  pathNumerator I Q Z i p / (roundInstance I).demand i

theorem commonLength_nonneg (I : Instance) (Q : ℕ) (Z : ℚ) (positive : 0 < Z)
    (a : Fin I.resourceCount) : 0 ≤ commonLength I Q Z a :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) ((roundInstance I).length_nonneg a)) positive.le

theorem integerRental_dominates (I : Instance) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    (roundInstance I).demand i * commonLength I Q Z a ≤ integerRental I Q Z i a := by
  calc
    _ = (Q : ℚ) * ((roundInstance I).demand i * (roundInstance I).length a) / Z := by
      unfold commonLength
      ring
    _ ≤ _ := Nat.le_ceil _

theorem integerRental_le (I : Instance) (Q A : ℕ) (Z : ℚ) (positive : 0 < Z)
    (i : Fin I.requestCount) (a : Fin I.resourceCount)
    (retained : (roundInstance I).demand i * (roundInstance I).length a ≤ (A : ℚ) * Z) :
    integerRental I Q Z i a ≤ A * Q := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ positive).mpr
  calc
    _ ≤ (Q : ℚ) * ((A : ℚ) * Z) := mul_le_mul_of_nonneg_left retained (Nat.cast_nonneg Q)
    _ = _ := by push_cast; ring

/-- The bound follows from the deletion threshold on each actual path resource. -/
theorem pathNumerator_le (I : Instance) (Q A : ℕ) (Z : ℚ) (positive : 0 < Z)
    (i : Fin I.requestCount) (p : Fin I.pathCount)
    (retained : ∀ a ∈ I.uses p,
      (roundInstance I).demand i * (roundInstance I).length a ≤ (A : ℚ) * Z) :
    pathNumerator I Q Z i p ≤ I.resourceCount * (A * Q) := by
  calc
    _ ≤ ∑ _a ∈ I.uses p, A * Q :=
      Finset.sum_le_sum fun a ha => integerRental_le I Q A Z positive i a (retained a ha)
    _ = (I.uses p).card * (A * Q) := by simp
    _ ≤ I.resourceCount * (A * Q) := by
      apply Nat.mul_le_mul_right
      simpa using Finset.card_le_card (Finset.subset_univ (I.uses p))

theorem pathLabel_nonneg (I : Instance) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) : 0 ≤ pathLabel I Q Z i p :=
  div_nonneg (Nat.cast_nonneg _) ((roundInstance I).demand_pos i).le

theorem pathLabel_dominates (I : Instance) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) :
    (∑ a ∈ I.uses p, commonLength I Q Z a) ≤ pathLabel I Q Z i p := by
  apply (le_div_iff₀ ((roundInstance I).demand_pos i)).mpr
  rw [mul_comm, Finset.mul_sum]
  have bound := Finset.sum_le_sum fun a (_ : a ∈ I.uses p) => integerRental_dominates I Q Z i a
  simpa only [pathNumerator, Nat.cast_sum] using bound

/-- A witness prefix keeps its common metric bound under a request change. -/
theorem pathLabel_dominates_prefix (I : Instance) (Q : ℕ) (Z : ℚ) (positive : 0 < Z)
    (i : Fin I.requestCount) (p : Fin I.pathCount) (initialResources : Finset (Fin I.resourceCount))
    (contained : initialResources ⊆ I.uses p) :
    (∑ a ∈ initialResources, commonLength I Q Z a) ≤ pathLabel I Q Z i p := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg contained
    (fun a _ _ => commonLength_nonneg I Q Z positive a)).trans (pathLabel_dominates I Q Z i p)

@[simp] theorem demand_mul_pathLabel (I : Instance) (Q : ℕ) (Z : ℚ)
    (i : Fin I.requestCount) (p : Fin I.pathCount) :
    (roundInstance I).demand i * pathLabel I Q Z i p = pathNumerator I Q Z i p := by
  unfold pathLabel
  exact mul_div_cancel₀ _ (ne_of_gt ((roundInstance I).demand_pos i))

theorem labeled_fractionalRental (I : Instance) (Q : ℕ) (Z : ℚ)
    (f : I.FractionalSolution) (i : Fin I.requestCount) :
    (roundInstance I).demand i * (∑ p, pathLabel I Q Z i p * f.flow i p) =
      ∑ p, (pathNumerator I Q Z i p : ℚ) * f.flow i p := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_assoc, demand_mul_pathLabel]

/-- The integer-scaled path objective, with common-denominator flow masses. -/
def integerObjective (I : Instance) (Q : ℕ) (Z : ℚ) (f : I.FractionalSolution) : ℚ :=
  (∑ a, (integerBuying I Q Z a : ℚ) * f.opening a) +
    ∑ i, ∑ p, (pathNumerator I Q Z i p : ℚ) * f.flow i p

theorem labeled_objective_eq (I : Instance) (Q : ℕ) (Z : ℚ) (f : I.FractionalSolution) :
    (∑ a, (integerBuying I Q Z a : ℚ) * f.opening a) +
      (∑ i, (roundInstance I).demand i * ∑ p, pathLabel I Q Z i p * f.flow i p) =
        integerObjective I Q Z f := by
  unfold integerObjective
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact labeled_fractionalRental I Q Z f i

#print axioms pathNumerator_le
#print axioms pathLabel_dominates_prefix
#print axioms labeled_objective_eq

end BuyAtBulkTight.WordRam
