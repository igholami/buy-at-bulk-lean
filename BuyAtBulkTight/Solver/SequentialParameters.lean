import BuyAtBulkTight.Solver.SequentialApproximation

set_option autoImplicit false

/-! The paper's concrete grid denominator and number of sweeps. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

def denominator (r h K : ℕ) : ℕ := r*h^2*K^2

theorem denominator_pos {r h K : ℕ} (hr : 0 < r) (hh : 0 < h) (hK : 0 < K) :
    0 < denominator r h K := by unfold denominator; positivity

theorem denominator_ge_two {r h K : ℕ} (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K) :
    2 ≤ denominator r h K := by
  have hrh : 1 ≤ r*h^2 := by
    have hp : 0 < r*h^2 := by positivity
    omega
  calc
    2 ≤ K^2 := by nlinarith
    _ = 1*K^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hrh

def parameters (r h K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K) : Parameters := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hm : (0 : ℝ) < denominator r h K := by exact_mod_cast denominator_pos hr hh (by omega)
  have hk4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hm2 : (2 : ℝ) ≤ denominator r h K := by exact_mod_cast denominator_ge_two hr hh hK
  have he : (1 : ℝ)/K ≤ 1/4 := (div_le_div_iff₀ hk (by norm_num)).mpr (by linarith)
  have hs : spacing (denominator r h K) ≤ 1/2 := by
    unfold spacing
    exact (div_le_div_iff₀ hm (by norm_num)).mpr (by linarith)
  exact {
    denominator := denominator r h K
    positive := denominator_pos hr hh (by omega)
    eta := 1/K
    eta_pos := by positivity
    eta_le := he
    cap_le := by linarith }

def sweepCount (M K : ℕ) : ℕ := K^2 * ⌈Real.log (2*(M : ℝ))⌉₊

theorem sweepCount_pos {M K : ℕ} (hM : 0 < M) (hK : 0 < K) : 0 < sweepCount M K := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hl : 0 < Real.log (2*(M : ℝ)) := Real.log_pos (by linarith)
  unfold sweepCount
  exact Nat.mul_pos (pow_pos hK _) (Nat.ceil_pos.mpr hl)

theorem sweepCount_horizon {M K : ℕ} (hK : 0 < K) :
    Real.log (2*(M : ℝ)) ≤ (sweepCount M K : ℝ)*((1 : ℝ)/K)^2 := by
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
  have he : (sweepCount M K : ℝ)*((1 : ℝ)/K)^2 = (⌈Real.log (2*(M : ℝ))⌉₊ : ℝ) := by
    simp only [sweepCount, Nat.cast_mul, Nat.cast_pow]
    field_simp [hk]
  rw [he]
  exact Nat.le_ceil _

theorem scaling_loss_le {eta eps : ℝ} (heta : 0 ≤ eta) (hquarter : eta ≤ 1/4)
    (heps : 9*eta ≤ eps) : (1+6*eta)*(1+eta) ≤ 1+eps := by
  have hprod : 0 ≤ eta*(1/4-eta) := mul_nonneg heta (by linarith)
  nlinarith

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P)

theorem buyingMass_le (Q : ℝ) (bound : ∀ v, S.buying v ≤ (h : ℝ)*Q) :
    S.buyingMass ≤ (Fintype.card R : ℝ)*(h : ℝ)*Q := by
  calc
    _ ≤ ∑ _v : R, (h : ℝ)*Q := Finset.sum_le_sum fun v _ => bound v
    _ = _ := by simp [mul_assoc]

theorem concrete_grid_error (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (Q : ℝ) (hQ : 0 ≤ Q) (bound : ∀ v, S.buying v ≤ (h : ℝ)*Q) :
    S.gridError (parameters (Fintype.card R) h K hr hh hK) ≤ 2*((1 : ℝ)/K)^2*Q := by
  have hrR : (0 : ℝ) < Fintype.card R := by exact_mod_cast hr
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hs := S.buyingMass_le Q bound
  change ((h : ℝ)+1)*spacing (denominator (Fintype.card R) h K)*S.buyingMass ≤ _
  have hfac : 0 ≤ ((h : ℝ)+1)*spacing (denominator (Fintype.card R) h K) := by
    exact mul_nonneg (by positivity) (spacing_pos (denominator_pos hr hh (by omega))).le
  calc
    _ ≤ ((h : ℝ)+1)*spacing (denominator (Fintype.card R) h K)*
      ((Fintype.card R : ℝ)*(h : ℝ)*Q) := mul_le_mul_of_nonneg_left hs hfac
    _ = (((h : ℝ)+1)/(h : ℝ))*((1 : ℝ)/K)^2*Q := by
      simp only [spacing, denominator, Nat.cast_mul, Nat.cast_pow]
      field_simp [hrR.ne', hhR.ne', hkR.ne'] <;> ring
    _ ≤ _ := by
      have hf : ((h : ℝ)+1)/(h : ℝ) ≤ 2 := (div_le_iff₀ hhR).mpr (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (sq_nonneg _)) hQ

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
