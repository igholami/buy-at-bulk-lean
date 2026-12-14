import BuyAtBulkTight.Solver.PaperSolver
import BuyAtBulkTight.Solver.SparseRestrictedOracle

/-!
# Sparse request oracles with the paper's resource parameters

This is the original bounded-cost preprocessing, with `r` determining `Q`
and `M` and the binary-logarithmic horizon determining the actual sequence of
updates.  Correctness uses a derived cost-support certificate.  The certificate
is absent from the definition of the run.
-/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.PaperSparsePreprocessed
open BuyAtBulk
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance (D : GraphData) (G : SimpleGraph (NodeReduction.Vertex D)) :
    DecidableRel G.Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable
variable (D : GraphData)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((NodeReduction.graph D).Path (.leaf i false) (.leaf i true))]

abbrev original := SparseRestricted.original D buying rental hb hc

def solve (r K : ℕ) (hr : 0 < r) (hh : 0 < D.requestCount) (hK : 4 ≤ K) (L : ℝ)
    (paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
      ((D.requestCount : ℝ) * L) i)) : (original D buying rental hb hc).FractionalRouting := by
  letI := paths
  let S := original D buying rental hb hc
  exact S.fromRestricted ((D.requestCount : ℝ) * L)
    ((S.restrictedSystem ((D.requestCount : ℝ) * L)).solvePaperRounded r K hr hh hK L
      (SparseRestricted.roundedOracle D buying rental hb hc
        ((D.requestCount : ℝ) * L) (costScale r D.requestCount K) L _
        (denominator_pos hr hh (by omega))))

theorem solve_approximation (r K : ℕ)
    (support : (original D buying rental hb hc).CostSupport r)
    (hr : 0 < r) (hh : 0 < D.requestCount) (hK : 4 ≤ K) {L eps : ℝ}
    (hL : 0 < L) (heps : 9 * ((1 : ℝ) / K) ≤ eps)
    (paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
      ((D.requestCount : ℝ) * L) i))
    (f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting, f.cost ≤ g.cost)
    (lower : L ≤ f.cost) (upper : f.cost ≤ (D.requestCount : ℝ) * L) :
    (solve D buying rental hb hc r K hr hh hK L paths).cost ≤ (1 + eps) * f.cost := by
  letI := paths
  let S := original D buying rental hb hc
  have avoid := S.optimal_avoids_above ((D.requestCount : ℝ) * L) f minimum upper
  let f' := S.toRestricted ((D.requestCount : ℝ) * L) f avoid
  have equal : f'.cost = f.cost :=
    (S.restricted_minimum ((D.requestCount : ℝ) * L) f minimum avoid).1
  have bounded := (S.restricted_coefficients_bounded
    ((D.requestCount : ℝ) * L) (by positivity)).1
  have lower' : L ≤ f'.cost := by rw [equal]; exact lower
  unfold solve
  rw [ResourceSystem.fromRestricted_cost]
  have result := (S.restrictedSystem ((D.requestCount : ℝ) * L)).solvePaperRounded_approximation
    r K (support.restricted _) hr hh hK hL heps bounded
    (SparseRestricted.roundedOracle D buying rental hb hc
      ((D.requestCount : ℝ) * L) (costScale r D.requestCount K) L _
      (denominator_pos hr hh (by omega))) f' lower'
  simpa only [equal] using result

def run (r K : ℕ) (hr : 0 < r) (hh : 0 < D.requestCount) (hK : 4 ≤ K) (L : ℝ)
    (fallback : (original D buying rental hb hc).FractionalRouting) :
    (original D buying rental hb hc).FractionalRouting :=
  if paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
      ((D.requestCount : ℝ) * L) i) then solve D buying rental hb hc r K hr hh hK L paths
  else fallback

theorem run_approximation (r K : ℕ)
    (support : (original D buying rental hb hc).CostSupport r)
    (hr : 0 < r) (hh : 0 < D.requestCount) (hK : 4 ≤ K) {L eps : ℝ}
    (hL : 0 < L) (heps : 9 * ((1 : ℝ) / K) ≤ eps)
    (fallback f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting, f.cost ≤ g.cost)
    (lower : L ≤ f.cost) (upper : f.cost ≤ (D.requestCount : ℝ) * L) :
    (run D buying rental hb hc r K hr hh hK L fallback).cost ≤ (1 + eps) * f.cost := by
  have paths := ((original D buying rental hb hc).optimum_restriction
    ((D.requestCount : ℝ) * L) f minimum upper).1
  rw [run, dite_eq_left paths]
  exact solve_approximation D buying rental hb hc r K support hr hh hK hL heps paths
    f minimum lower upper

end BuyAtBulkTight.Solver.Sequential.PaperSparsePreprocessed

#print axioms BuyAtBulkTight.Solver.Sequential.PaperSparsePreprocessed.run_approximation
