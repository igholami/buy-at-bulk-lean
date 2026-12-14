import BuyAtBulkTight.Solver.SparseRestrictedOracle

set_option autoImplicit false
/-! Bounded-cost preprocessing with the sparse request-specific flow oracle.
Every flow subproblem uses the actual n+m+2 carrier. The grid denominator
and cost scale still use the full mathematical resource carrier; this module
does not assert a running-time bound or a sparse state representation. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparsePreprocessed
open BuyAtBulk
local instance sparsePreprocessedDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sparsePreprocessedDecRel (D : GraphData)
    (G : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel G.Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable
variable (D : GraphData)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((NodeReduction.graph D).Path (.leaf i false) (.leaf i true))]

abbrev original := SparseRestricted.original D buying rental hb hc

def solve (K : ℕ) (hh : 0 < D.requestCount) (hK : 4 ≤ K) (L : ℝ)
    (paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
      ((D.requestCount : ℝ)*L) i)) : (original D buying rental hb hc).FractionalRouting := by
  letI := paths
  have hv : 0 < Fintype.card (NodeReduction.Vertex D) := Fintype.card_pos_iff.mpr ⟨NodeReduction.Vertex.leaf ⟨0,hh⟩ false⟩
  let S := original D buying rental hb hc
  exact S.fromRestricted ((D.requestCount : ℝ)*L)
    ((S.restrictedSystem ((D.requestCount : ℝ)*L)).solveRounded K hv hh hK L
      (SparseRestricted.roundedOracle D buying rental hb hc
        ((D.requestCount : ℝ)*L) (costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K) L _
        (denominator_pos hv hh (by omega))))

theorem solve_approximation (K : ℕ) (hh : 0 < D.requestCount) (hK : 4 ≤ K) {L eps : ℝ}
    (hL : 0 < L) (heps : 9*((1 : ℝ)/K) ≤ eps)
    (paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
      ((D.requestCount : ℝ)*L) i))
    (f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting,
      f.cost ≤ g.cost) (lower : L ≤ f.cost) (upper : f.cost ≤ (D.requestCount : ℝ)*L) :
    (solve D buying rental hb hc K hh hK L paths).cost ≤ (1+eps)*f.cost := by
  letI := paths
  let S := original D buying rental hb hc
  have hv : 0 < Fintype.card (NodeReduction.Vertex D) := Fintype.card_pos_iff.mpr ⟨NodeReduction.Vertex.leaf ⟨0,hh⟩ false⟩
  have avoid := S.optimal_avoids_above ((D.requestCount : ℝ)*L) f minimum upper
  let f' := S.toRestricted ((D.requestCount : ℝ)*L) f avoid
  have equal : f'.cost = f.cost := (S.restricted_minimum ((D.requestCount : ℝ)*L) f minimum avoid).1
  have bounded := (S.restricted_coefficients_bounded ((D.requestCount : ℝ)*L) (by positivity)).1
  have lower' : L ≤ f'.cost := by rw [equal]; exact lower
  unfold solve
  rw [ResourceSystem.fromRestricted_cost]
  have result := (S.restrictedSystem ((D.requestCount : ℝ)*L)).solveRounded_approximation K hv hh hK hL heps
    bounded (SparseRestricted.roundedOracle D buying rental hb hc
      ((D.requestCount : ℝ)*L) (costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K) L _
      (denominator_pos hv hh (by omega))) f' lower'
  simpa only [equal] using result

/-- This definition inspects the restricted paths and its own flow computation.
It does not take an optimum or a desired accuracy certificate as data. -/
def run (K : ℕ) (hh : 0 < D.requestCount) (hK : 4 ≤ K) (L : ℝ)
    (fallback : (original D buying rental hb hc).FractionalRouting) :
    (original D buying rental hb hc).FractionalRouting :=
  if paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath
      ((D.requestCount : ℝ)*L) i) then solve D buying rental hb hc K hh hK L paths
  else fallback

theorem run_approximation (K : ℕ) (hh : 0 < D.requestCount) (hK : 4 ≤ K) {L eps : ℝ}
    (hL : 0 < L) (heps : 9*((1 : ℝ)/K) ≤ eps)
    (fallback f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting,
      f.cost ≤ g.cost) (lower : L ≤ f.cost) (upper : f.cost ≤ (D.requestCount : ℝ)*L) :
    (run D buying rental hb hc K hh hK L fallback).cost ≤ (1+eps)*f.cost := by
  have paths := ((original D buying rental hb hc).optimum_restriction
    ((D.requestCount : ℝ)*L) f minimum upper).1
  rw [run,dite_eq_left paths]
  exact solve_approximation D buying rental hb hc K hh hK hL heps paths
    f minimum lower upper

end BuyAtBulkTight.Solver.Sequential.SparsePreprocessed

#print axioms BuyAtBulkTight.Solver.Sequential.SparsePreprocessed.run_approximation
