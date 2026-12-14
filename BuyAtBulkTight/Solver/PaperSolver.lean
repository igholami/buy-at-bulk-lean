import BuyAtBulkTight.Solver.CostSupport
import BuyAtBulkTight.Solver.PaperParameters

/-!
# Sequential optimization with the literal paper parameters

The run uses the original resource bound `r`, the grid denominator
`r * h^2 * K^2`, and the integer binary-logarithmic horizon.  The resource
support is used only by the proof.  It is not an additional input to the run
and does not restrict the feasible routings.
-/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P)

def solvePaperExecution (r K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator r h K)) : S.FractionalRouting × ℕ :=
  S.recordedSelection (parameters r h K hr hh hK) oracle hh initialFlows
    (paperSweepCount (denominator r h K) K)

def solvePaper (r K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator r h K)) : S.FractionalRouting :=
  (S.solvePaperExecution r K hr hh hK oracle).1

theorem solvePaper_eq_bestCandidate (r K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator r h K)) :
    S.solvePaper r K hr hh hK oracle =
      S.bestCandidate (parameters r h K hr hh hK) oracle hh
        (paperSweepCount (denominator r h K) K)
        (paperSweepCount_pos (denominator_pos hr hh (by omega)) (by omega)) :=
  S.recordedSelection_output (parameters r h K hr hh hK) oracle hh initialFlows
    (paperSweepCount (denominator r h K) K)
    (paperSweepCount_pos (denominator_pos hr hh (by omega)) (by omega))

theorem solvePaperExecution_calls (r K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator r h K)) :
    (S.solvePaperExecution r K hr hh hK oracle).2 =
      h * paperSweepCount (denominator r h K) K :=
  S.recordedSelection_calls (parameters r h K hr hh hK) oracle hh initialFlows
    (paperSweepCount (denominator r h K) K)

theorem solvePaper_approximation (r K : ℕ) (support : S.CostSupport r)
    (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator r h K))
    (Q : ℝ) (hQ : 0 ≤ Q) (coefficient_bound : ∀ v, S.buying v ≤ (h : ℝ) * Q)
    (f : S.FractionalRouting) (lower : Q ≤ f.cost) :
    (S.solvePaper r K hr hh hK oracle).cost ≤ (1 + 6 * ((1 : ℝ) / K)) * f.cost := by
  rw [S.solvePaper_eq_bestCandidate]
  let c := parameters r h K hr hh hK
  have hgrid : S.gridError c ≤ 2 * c.eta ^ 2 * f.cost := by
    apply (support.grid_error K hr hh hK Q hQ coefficient_bound).trans
    exact mul_le_mul_of_nonneg_left lower (by positivity)
  exact S.bestCandidate_approximation c oracle hh _ _
    (paperSweepCount_horizon (denominator_pos hr hh (by omega)) (by omega)) f hgrid

/-- Actual output transport after the paper's upward coefficient rounding. -/
def solvePaperRounded (r K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (L : ℝ) (oracle : (S.rounded (costScale r h K) L).ExcessOracle (denominator r h K)) :
    S.FractionalRouting :=
  S.fromRounded (costScale r h K) L
    ((S.rounded (costScale r h K) L).solvePaper r K hr hh hK oracle)

theorem solvePaperRounded_approximation (r K : ℕ) (support : S.CostSupport r)
    (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    {L eps : ℝ} (hL : 0 < L) (heps : 9 * ((1 : ℝ) / K) ≤ eps)
    (hb : ∀ v, S.buying v ≤ (h : ℝ) * L)
    (oracle : (S.rounded (costScale r h K) L).ExcessOracle (denominator r h K))
    (f : S.FractionalRouting) (lower : L ≤ f.cost) :
    (S.solvePaperRounded r K hr hh hK L oracle).cost ≤ (1 + eps) * f.cost := by
  let Q := costScale r h K
  let S' := S.rounded Q L
  have hkN : 0 < K := by omega
  have hk : (0 : ℝ) < K := by exact_mod_cast hkN
  have hk4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hQ : 0 < Q := costScale_pos hr hh hkN
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hscaled : (Q : ℝ) ≤ (S.toRounded Q L f).cost := by
    calc
      _ = (Q : ℝ) / L * L := by field_simp [hL.ne']
      _ ≤ (Q : ℝ) / L * f.cost := mul_le_mul_of_nonneg_left lower (by positivity)
      _ ≤ _ := S.toRounded_cost_lower Q L f
  have hrun := S'.solvePaper_approximation r K (support.rounded Q L) hr hh hK
    oracle (Q : ℝ) hq.le (S.rounded_buying_bounded Q hL hb)
    (S.toRounded Q L f) hscaled
  have hround := support.toRounded_cost_relative K hkN hh hL f lower
  have hrecover := S.fromRounded_cost_le Q hQ hL (S'.solvePaper r K hr hh hK oracle)
  have hquarter : (1 : ℝ) / K ≤ 1 / 4 :=
    (div_le_div_iff₀ hk (by norm_num)).mpr (by linarith)
  have hloss := scaling_loss_le (show 0 ≤ (1 : ℝ) / K by positivity) hquarter heps
  have hcost : 0 ≤ f.cost := add_nonneg f.buying_nonneg f.rental_nonneg
  calc
    _ ≤ L / (Q : ℝ) * (S'.solvePaper r K hr hh hK oracle).cost := hrecover
    _ ≤ L / (Q : ℝ) * ((1 + 6 * ((1 : ℝ) / K)) * (S.toRounded Q L f).cost) :=
      mul_le_mul_of_nonneg_left hrun (by positivity)
    _ ≤ L / (Q : ℝ) * ((1 + 6 * ((1 : ℝ) / K)) *
        ((1 + (1 : ℝ) / K) * ((Q : ℝ) / L * f.cost))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hround (by positivity)
    _ = ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) * f.cost := by
      field_simp [hq.ne', hL.ne', hk.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hloss hcost

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.solvePaper_approximation
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.solvePaperRounded_approximation
