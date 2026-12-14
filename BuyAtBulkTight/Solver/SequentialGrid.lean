import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Upward grid rounding and the actual sequential update invariants. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential

def spacing (M : ℕ) : ℝ := 1 / M
def gridRound (M : ℕ) (x : ℝ) : ℝ := (⌈(M : ℝ) * x⌉₊ : ℝ) / M
def OnGrid (M : ℕ) (x : ℝ) : Prop := ∃ k : ℕ, x = (k : ℝ) / M

theorem spacing_pos {M : ℕ} (hM : 0 < M) : 0 < spacing M := by
  unfold spacing
  positivity

theorem gridRound_ge {M : ℕ} (hM : 0 < M) (x : ℝ) : x ≤ gridRound M x := by
  have hmr : (0 : ℝ) < M := by exact_mod_cast hM
  apply (le_div_iff₀ hmr).mpr
  simpa [mul_comm] using Nat.le_ceil ((M : ℝ) * x)

theorem gridRound_le_add {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 ≤ x) :
    gridRound M x ≤ x + spacing M := by
  have hmr : (0 : ℝ) < M := by exact_mod_cast hM
  apply (div_le_iff₀ hmr).mpr
  have hc := (Nat.ceil_lt_add_one (mul_nonneg hmr.le hx)).le
  unfold spacing
  field_simp
  nlinarith

theorem gridRound_mono {M : ℕ} (hM : 0 < M) : Monotone (gridRound M) := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg M))

theorem gridRound_onGrid (M : ℕ) (x : ℝ) : OnGrid M (gridRound M x) :=
  ⟨_, rfl⟩

theorem gridRound_eq {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : OnGrid M x) :
    gridRound M x = x := by
  obtain ⟨k, rfl⟩ := hx
  unfold gridRound
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  rw [mul_div_cancel₀ _ hm, Nat.ceil_natCast]

theorem gridRound_lower {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x) :
    spacing M ≤ gridRound M x := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  exact_mod_cast Nat.one_le_ceil_iff.mpr (mul_pos hm hx)

def update (M : ℕ) (eta x u : ℝ) : ℝ := gridRound M (x * (1 + eta * u))
def discount (M : ℕ) (eta x : ℝ) : ℝ := gridRound M ((1 - eta) * x)

theorem update_ge {M : ℕ} (hM : 0 < M) {eta x u : ℝ}
    (heta : 0 ≤ eta) (hx : 0 ≤ x) (hu : 0 ≤ u) : x ≤ update M eta x u := by
  have hg : 0 ≤ x * (eta * u) := mul_nonneg hx (mul_nonneg heta hu)
  exact (by nlinarith : x ≤ x * (1 + eta * u)).trans (gridRound_ge hM _)

theorem update_le {M : ℕ} (hM : 0 < M) {eta x u : ℝ}
    (heta : 0 ≤ eta) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    update M eta x u - x ≤ eta * u * x + spacing M := by
  have hr := gridRound_le_add hM (mul_nonneg hx (by positivity : 0 ≤ 1 + eta * u))
  change update M eta x u ≤ _ at hr
  nlinarith

theorem update_cap {M : ℕ} (hM : 0 < M) {eta x u : ℝ}
    (heta : 0 ≤ eta) (hx : 0 ≤ x) (hgrid : OnGrid M x)
    (hcap : x ≤ 1 + eta + spacing M) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hstop : 1 ≤ x → u = 0) : update M eta x u ≤ 1 + eta + spacing M := by
  by_cases hlarge : 1 ≤ x
  · simp only [update, hstop hlarge, mul_zero, add_zero, mul_one]
    exact (gridRound_eq hM hgrid).le.trans hcap
  · have hsmall : x ≤ 1 := le_of_lt (lt_of_not_ge hlarge)
    have hf : x * (1 + eta * u) ≤ 1 + eta := by
      calc
        _ ≤ 1 * (1 + eta * u) := mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ ≤ _ := by nlinarith
    exact (gridRound_le_add hM (mul_nonneg hx (by positivity))).trans (by linarith)

theorem discount_le {M : ℕ} (hM : 0 < M) {eta x : ℝ}
    (heta : 0 ≤ eta) (hx : 0 ≤ x) (hgrid : OnGrid M x) : discount M eta x ≤ x := by
  exact (gridRound_mono hM (by nlinarith : (1 - eta) * x ≤ x)).trans_eq (gridRound_eq hM hgrid)

theorem discount_lower {M : ℕ} (hM : 0 < M) {eta x : ℝ}
    (heta : eta < 1) (hx : 0 < x) : spacing M ≤ discount M eta x :=
  gridRound_lower hM (mul_pos (by linarith) hx)

theorem normalize_nonneg {beta p : ℝ} (hb : 0 ≤ beta) (hp : 0 ≤ p) : 0 ≤ p / beta :=
  div_nonneg hp hb

theorem normalize_le_one {beta p : ℝ} (hb : 0 ≤ beta) (hp : p ≤ beta) : p / beta ≤ 1 := by
  rcases eq_or_lt_of_le hb with he | hb
  · simp [← he]
  · exact (div_le_one hb).mpr hp

theorem normalize_cancel {beta p : ℝ} (hb : 0 ≤ beta) (hp0 : 0 ≤ p) (hpb : p ≤ beta) :
    beta * (p / beta) = p := by
  rcases eq_or_lt_of_le hb with he | hb
  · have hp : p = 0 := by linarith
    simp [hp]
  · field_simp [hb.ne']

end BuyAtBulkTight.Solver.Sequential
