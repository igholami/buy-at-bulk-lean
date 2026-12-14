import BuyAtBulk.Model.RationalLP.Vertices
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Specification
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PrimalDual.Basic

/-! Exact finite-coordinate input and output correspondence for the rational
RAM optimizer. The external convention is maximization, so the input cost
vector is the negative of the buy-at-bulk minimization objective. -/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.RationalLPEncoding
open BuyAtBulk OAI.Optimization.LinearProgramming Matrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {J C : Type} [Fintype J] [Fintype C] {m d : ℕ}
variable (P : RationalLP.Problem J C) (rows : Fin m ≃ C) (columns : Fin d ≃ J)

def encode (x : J → ℚ) : Fin d → ℚ := fun j => x (columns j)
def decode (x : Fin d → ℚ) : J → ℚ := fun j => x (columns.symm j)

@[simp] theorem decode_encode (x : J → ℚ) : decode columns (encode columns x) = x := by
  funext j
  simp [encode, decode]

@[simp] theorem encode_decode (x : Fin d → ℚ) : encode columns (decode columns x) = x := by
  funext j
  simp [encode, decode]

def matrix : Matrix (Fin m) (Fin d) ℚ :=
  fun i j => P.row (rows i) (Pi.single (columns j) 1)

def bound : Fin m → ℚ := fun i => P.bound (rows i)
def objective : Fin d → ℚ := fun j => -P.objective (Pi.single (columns j) 1)
def input : List ℚ := lpInput (matrix P rows columns) (bound P rows) ++
  List.ofFn (objective P columns)

private theorem form_expansion (form : (J → ℚ) →ₗ[ℚ] ℚ) (x : J → ℚ) :
    form x = ∑ j, form (Pi.single j 1) * x j := by
  have expansion : x = ∑ j, x j • Pi.single j (1 : ℚ) := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using (Finset.univ_sum_single x).symm
  calc
    form x = form (∑ j, x j • Pi.single j (1 : ℚ)) := congrArg form expansion
    _ = ∑ j, form (Pi.single j 1) * x j := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem numbered_form (form : (J → ℚ) →ₗ[ℚ] ℚ) (x : Fin d → ℚ) :
    (∑ j, form (Pi.single (columns j) 1) * x j) = form (decode columns x) := by
  rw [form_expansion]
  apply Fintype.sum_equiv columns
  intro j
  simp [decode]

theorem matrix_mulVec (x : Fin d → ℚ) (i : Fin m) :
    (matrix P rows columns *ᵥ x) i = P.row (rows i) (decode columns x) :=
  numbered_form columns (P.row (rows i)) x

theorem objective_dot (x : Fin d → ℚ) :
    objective P columns ⬝ᵥ x = -P.objective (decode columns x) := by
  simp only [objective, dotProduct, neg_mul, Finset.sum_neg_distrib]
  rw [numbered_form]

theorem feasible_iff (x : Fin d → ℚ) :
    Feasible (matrix P rows columns) (bound P rows) x ↔ P.Feasible (decode columns x) := by
  constructor
  · intro h c
    simpa only [matrix_mulVec, bound, Equiv.apply_symm_apply] using h (rows.symm c)
  · intro h i
    simpa only [matrix_mulVec, bound] using h (rows i)

theorem encoded_feasible_iff (x : J → ℚ) :
    Feasible (matrix P rows columns) (bound P rows) (encode columns x) ↔ P.Feasible x := by
  rw [feasible_iff, decode_encode]

theorem certificate_excluded (seed : J → ℚ) (hseed : P.Feasible seed)
    (y : Fin m → ℚ) : ¬ Certificate (matrix P rows columns) (bound P rows) y := by
  intro cert
  have sparse : PrimalDual.SparseCertificate (matrix P rows columns) (bound P rows) y :=
    ⟨cert.1, cert.2.1, cert.2.2.1, cert.2.2.2⟩
  exact sparse.excludes (encode columns seed) ((encoded_feasible_iff P rows columns seed).2 hseed)

theorem improving_ray_excluded (cube : P.InUnitCube)
    (base direction : Fin d → ℚ)
    (feasible : Feasible (matrix P rows columns) (bound P rows) base)
    (ray : matrix P rows columns *ᵥ direction ≤ 0)
    (gain : objective P columns ⬝ᵥ direction = 1) : False := by
  have hbase := (feasible_iff P rows columns base).1 feasible
  obtain ⟨best, hbest, minimum⟩ := P.minimum_attained cube ⟨decode columns base, hbase⟩
  let amount := P.objective (decode columns base) - P.objective best + 1
  have positive : 0 ≤ amount := by
    have := minimum _ hbase
    dsimp [amount]
    linarith
  have direction_row (c : C) : P.row c (decode columns direction) ≤ 0 := by
    simpa only [matrix_mulVec, Equiv.apply_symm_apply, Pi.zero_apply] using ray (rows.symm c)
  have direction_obj : P.objective (decode columns direction) = -1 := by
    rw [objective_dot] at gain
    linarith
  have feasible' : P.Feasible (decode columns base + amount • decode columns direction) := by
    intro c
    simp only [map_add, map_smul, smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos positive (direction_row c))).trans
      (hbase c)
  have contradiction := minimum _ feasible'
  simp only [map_add, map_smul, smul_eq_mul, direction_obj] at contradiction
  dsimp [amount] at contradiction
  linarith

/-- For a nonempty compact LP, the returned machine state must contain an
optimum. The returned coordinates themselves are the minimizer. -/
theorem optimization_output_minimum (cube : P.InUnitCube)
    (seed : J → ℚ) (hseed : P.Feasible seed) (s : RAM.State ℚ)
    (output : OptimizationOutput (matrix P rows columns) (bound P rows)
      (objective P columns) s) :
    s.output = some 1 ∧ P.Feasible (decode columns (readVector s 0 d)) ∧
      ∀ other, P.Feasible other →
        P.objective (decode columns (readVector s 0 d)) ≤ P.objective other := by
  rcases output with ⟨_, cert⟩ | ⟨tag, feasible, _, _, value, _, optimum⟩ |
      ⟨_, feasible, ray, gain⟩
  · exact (certificate_excluded P rows columns seed hseed _ cert).elim
  · refine ⟨tag, (feasible_iff P rows columns _).1 feasible, ?_⟩
    intro other hother
    have comparison := optimum (encode columns other)
      ((encoded_feasible_iff P rows columns other).2 hother)
    rw [objective_dot, decode_encode] at comparison
    rw [objective_dot] at value
    linarith
  · exact (improving_ray_excluded P rows columns cube _ _ feasible ray gain).elim

end BuyAtBulkTight.Tariff.RationalLPEncoding
