import BuyAtBulk.EdgeOnlyGap.Items.StoredRealLowerBound
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

/-! Exact rational-to-real optimum transfer for a finite rational linear program. -/
noncomputable section
namespace BuyAtBulkTight.RationalRealLP
open BuyAtBulk
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {J C : Type} [Fintype J] [Fintype C]

def realEval (form : (J → ℚ) →ₗ[ℚ] ℚ) (x : J → ℝ) : ℝ :=
  ∑ j, (form (Pi.single j 1) : ℝ) * x j

@[simp] theorem realEval_zero (x : J → ℝ) : realEval (0 : (J → ℚ) →ₗ[ℚ] ℚ) x = 0 := by
  simp [realEval]

@[simp] theorem realEval_proj (j : J) (x : J → ℝ) : realEval (LinearMap.proj j) x = x j := by
  unfold realEval
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_apply, hkj, Ne.symm hkj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

@[simp] theorem realEval_add (f g : (J → ℚ) →ₗ[ℚ] ℚ) (x : J → ℝ) :
    realEval (f + g) x = realEval f x + realEval g x := by
  simp [realEval, add_mul, Finset.sum_add_distrib]

@[simp] theorem realEval_neg (f : (J → ℚ) →ₗ[ℚ] ℚ) (x : J → ℝ) :
    realEval (-f) x = -realEval f x := by
  simp [realEval, Finset.sum_neg_distrib]

@[simp] theorem realEval_sub (f g : (J → ℚ) →ₗ[ℚ] ℚ) (x : J → ℝ) :
    realEval (f - g) x = realEval f x - realEval g x := by
  simp [realEval, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem realEval_smul (q : ℚ) (f : (J → ℚ) →ₗ[ℚ] ℚ) (x : J → ℝ) :
    realEval (q • f) x = (q : ℝ) * realEval f x := by
  simp [realEval, mul_assoc, Finset.mul_sum]

@[simp] theorem realEval_sum {K : Type} (s : Finset K)
    (f : K → (J → ℚ) →ₗ[ℚ] ℚ) (x : J → ℝ) :
    realEval (∑ k ∈ s, f k) x = ∑ k ∈ s, realEval (f k) x := by
  simp only [realEval, LinearMap.sum_apply, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

def RealFeasible (P : RationalLP.Problem J C) (x : J → ℝ) : Prop :=
  ∀ c, realEval (P.row c) x ≤ (P.bound c : ℝ)

private theorem form_expansion (form : (J → ℚ) →ₗ[ℚ] ℚ) (x : J → ℚ) :
    form x = ∑ j, form (Pi.single j 1) * x j := by
  have expansion : x = ∑ j, x j • Pi.single j (1 : ℚ) := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using (Finset.univ_sum_single x).symm
  calc
    form x = form (∑ j, x j • Pi.single j (1 : ℚ)) := congrArg form expansion
    _ = ∑ j, form (Pi.single j 1) * x j := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]

def stored (P : RationalLP.Problem J C) :
    PolynomialLP.Stored (n := Fintype.card J) (m := Fintype.card C) where
  coefficients := Vector.ofFn fun i => Vector.ofFn fun j =>
    P.row ((Fintype.equivFin C).symm i) (Pi.single ((Fintype.equivFin J).symm j) 1)
  bounds := Vector.ofFn fun i => P.bound ((Fintype.equivFin C).symm i)
  objective := Vector.ofFn fun j => P.objective (Pi.single ((Fintype.equivFin J).symm j) 1)

def encode {K : Type} (x : J → K) : Fin (Fintype.card J) → K :=
  fun j => x ((Fintype.equivFin J).symm j)

def decode {K : Type} (x : Fin (Fintype.card J) → K) : J → K :=
  fun j => x (Fintype.equivFin J j)

@[simp] theorem decode_encode {K : Type} (x : J → K) : decode (encode x) = x := by
  funext j
  simp [decode, encode]

theorem stored_row (P : RationalLP.Problem J C) (i : Fin (Fintype.card C))
    (x : Fin (Fintype.card J) → ℚ) :
    (stored P).problem.row i x = P.row ((Fintype.equivFin C).symm i) (decode x) := by
  simp only [PolynomialLP.Stored.problem, stored, Vector.getElem_ofFn, PolynomialLP.rowForm_apply]
  rw [form_expansion]
  apply Fintype.sum_equiv (Fintype.equivFin J).symm
  intro j
  simp [decode]

theorem stored_feasible (P : RationalLP.Problem J C) (x : Fin (Fintype.card J) → ℚ) :
    (stored P).problem.Feasible x ↔ P.Feasible (decode x) := by
  constructor
  · intro hx c
    have h := hx (Fintype.equivFin C c)
    rw [stored_row] at h
    simpa [stored, PolynomialLP.Stored.problem] using h
  · intro hx i
    rw [stored_row]
    simpa [stored, PolynomialLP.Stored.problem] using hx ((Fintype.equivFin C).symm i)

theorem stored_objective (P : RationalLP.Problem J C) (x : Fin (Fintype.card J) → ℚ) :
    (stored P).problem.objective x = P.objective (decode x) := by
  simp only [PolynomialLP.Stored.problem, stored, Vector.getElem_ofFn, PolynomialLP.rowForm_apply]
  rw [form_expansion]
  apply Fintype.sum_equiv (Fintype.equivFin J).symm
  intro j
  simp [decode]

theorem stored_real_row (P : RationalLP.Problem J C) (i : Fin (Fintype.card C)) (x : J → ℝ) :
    (∑ j : Fin (Fintype.card J), ((stored P).coefficients[i.val][j.val] : ℝ) * encode x j) =
      realEval (P.row ((Fintype.equivFin C).symm i)) x := by
  simp only [stored, Vector.getElem_ofFn, realEval, encode]
  exact Fintype.sum_equiv (Fintype.equivFin J).symm _ _ (fun _ => rfl)

theorem stored_real_objective (P : RationalLP.Problem J C) (x : J → ℝ) :
    (∑ j : Fin (Fintype.card J), ((stored P).objective[j.val] : ℝ) * encode x j) =
      realEval P.objective x := by
  simp only [stored, Vector.getElem_ofFn, realEval, encode]
  exact Fintype.sum_equiv (Fintype.equivFin J).symm _ _ (fun _ => rfl)

/-- A rational minimizer of a bounded rational LP is a lower bound for every
real feasible point of the same rational inequalities. -/
theorem minimum_le_real (P : RationalLP.Problem J C) (y : J → ℚ) (hy : P.Feasible y)
    (cube : P.InUnitCube)
    (minimum : ∀ z, P.Feasible z → P.objective y ≤ P.objective z)
    (x : J → ℝ) (hx : RealFeasible P x) (hxbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    (P.objective y : ℝ) ≤ realEval P.objective x := by
  have hy' : (stored P).problem.Feasible (encode y) := by
    rw [stored_feasible, decode_encode]
    exact hy
  have hybox : ∀ j, 0 ≤ encode y j ∧ encode y j ≤ 1 :=
    fun j => cube y hy ((Fintype.equivFin J).symm j)
  have hx' : PolynomialLP.RealFeasible (stored P) (encode x) := by
    intro i
    rw [stored_real_row]
    simpa [stored] using hx ((Fintype.equivFin C).symm i)
  have h := EdgeOnlyGap.storedRealLowerBound (stored P) (encode y) hy' hybox (by
      intro z hz _
      rw [stored_objective, decode_encode, stored_objective]
      exact minimum (decode z) ((stored_feasible P z).mp hz))
    (encode x) hx' (fun j => hxbox ((Fintype.equivFin J).symm j))
  rwa [stored_objective, decode_encode, stored_real_objective] at h

end BuyAtBulkTight.RationalRealLP
