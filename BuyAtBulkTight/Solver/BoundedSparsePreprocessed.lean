import BuyAtBulkTight.Solver.BoundedScaling
import BuyAtBulkTight.Solver.SparseRestrictedOracle

/-!
# The actual bounded-instance sequential run after sparse deletion

The aspect bound is `A`, independently of the number of requests. This
implements the Section 13 change from `h*L` to `A*Z`, with literal
`Q=2*r*h*K`, `M=r*h*A*K^2`, and the binary-logarithmic sweep count.
The optimum is a comparator in the proof and is absent from the run.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.BoundedSparsePreprocessed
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

variable (r A K : ℕ) (hr : 0 < r) (hh : 0 < D.requestCount)
  (hA : 0 < A) (hK : 4 ≤ K) (Z : ℝ)
  (paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath ((A : ℝ) * Z) i))

def scaledSolve :
    (((original D buying rental hb hc).restrictedSystem ((A : ℝ) * Z)).rounded
      (costScale r D.requestCount K) Z).FractionalRouting := by
  letI := paths
  let S := original D buying rental hb hc
  exact (S.restrictedSystem ((A : ℝ) * Z)).boundedScaledRun r A K hr hh hA hK Z
    (SparseRestricted.roundedOracle D buying rental hb hc ((A : ℝ) * Z)
      (costScale r D.requestCount K) Z (boundedDenominator r D.requestCount A K)
      (boundedDenominator_pos hr hh hA (by omega)))

def solve : (original D buying rental hb hc).FractionalRouting := by
  letI := paths
  let S := original D buying rental hb hc
  exact S.fromRestricted ((A : ℝ) * Z)
    ((S.restrictedSystem ((A : ℝ) * Z)).fromRounded (costScale r D.requestCount K) Z
      (scaledSolve D buying rental hb hc r A K hr hh hA hK Z paths))

theorem scaledSolve_bounds
    (support : (original D buying rental hb hc).CostSupport r) (hZ : 0 < Z)
    (f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting, f.cost ≤ g.cost)
    (lower : Z ≤ f.cost) (upper : f.cost ≤ (A : ℝ) * Z) :
    (scaledSolve D buying rental hb hc r A K hr hh hA hK Z paths).cost ≤
        ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) *
          ((costScale r D.requestCount K : ℝ) / Z * f.cost) ∧
    (scaledSolve D buying rental hb hc r A K hr hh hA hK Z paths).cost ≤
        (1 + 6 * ((1 : ℝ) / K)) * (((A : ℝ) + 1) * (costScale r D.requestCount K : ℝ)) := by
  letI := paths
  let S := original D buying rental hb hc
  have avoid := S.optimal_avoids_above ((A : ℝ) * Z) f minimum upper
  let f' := S.toRestricted ((A : ℝ) * Z) f avoid
  have equal : f'.cost = f.cost := (S.restricted_minimum _ f minimum avoid).1
  have bounded := (S.restricted_coefficients_bounded ((A : ℝ) * Z) (by positivity)).1
  have lower' : Z ≤ f'.cost := by rw [equal]; exact lower
  have upper' : f'.cost ≤ (A : ℝ) * Z := by rw [equal]; exact upper
  let oracle := SparseRestricted.roundedOracle D buying rental hb hc ((A : ℝ) * Z)
    (costScale r D.requestCount K) Z (boundedDenominator r D.requestCount A K)
    (boundedDenominator_pos hr hh hA (by omega))
  constructor
  · have bound := (S.restrictedSystem ((A : ℝ) * Z)).boundedScaledRun_original_comparison
      r A K (support.restricted _) hr hh hA hK hZ bounded oracle f' lower'
    simpa only [scaledSolve, oracle, equal] using bound
  · have bound := (S.restrictedSystem ((A : ℝ) * Z)).boundedScaledRun_cost_cap
      r A K (support.restricted _) hr hh hA hK hZ bounded oracle f' lower' upper'
    exact bound

theorem solve_approximation
    (support : (original D buying rental hb hc).CostSupport r) (hZ : 0 < Z)
    (f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting, f.cost ≤ g.cost)
    (lower : Z ≤ f.cost) (upper : f.cost ≤ (A : ℝ) * Z) :
    (solve D buying rental hb hc r A K hr hh hA hK Z paths).cost ≤
      ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) * f.cost := by
  letI := paths
  let S := original D buying rental hb hc
  let Q := costScale r D.requestCount K
  have hQ : 0 < Q := costScale_pos hr hh (by omega)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have result := (scaledSolve_bounds D buying rental hb hc r A K hr hh hA hK Z paths
    support hZ f minimum lower upper).1
  have recovery := (S.restrictedSystem ((A : ℝ) * Z)).fromRounded_cost_le Q hQ hZ
    (scaledSolve D buying rental hb hc r A K hr hh hA hK Z paths)
  unfold solve
  rw [ResourceSystem.fromRestricted_cost]
  apply recovery.trans
  calc
    _ ≤ Z / (Q : ℝ) *
        (((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) * ((Q : ℝ) / Z * f.cost)) :=
      mul_le_mul_of_nonneg_left result (by positivity)
    _ = _ := by field_simp [hQR.ne', hZ.ne']

theorem scaledSolve_onGrid :
    ResourceSystem.FractionalRouting.OnGrid
      (((original D buying rental hb hc).restrictedSystem ((A : ℝ) * Z)).rounded
        (costScale r D.requestCount K) Z)
      (boundedDenominator r D.requestCount A K)
      (scaledSolve D buying rental hb hc r A K hr hh hA hK Z paths) := by
  letI := paths
  apply ResourceSystem.solveBounded_onGrid
  exact SparseRestricted.roundedOracle_grid D buying rental hb hc _ _ _ _ _

theorem scaledSolve_sparse (i : Fin D.requestCount) :
    ((scaledSolve D buying rental hb hc r A K hr hh hA hK Z paths).flow i).positiveSupport.card ≤
      4 * D.graph.edgeFinset.card + 5 := by
  letI := paths
  apply ResourceSystem.solveBounded_sparse
  exact SparseRestricted.roundedOracle_sparse D buying rental hb hc _ _ _ _ _

omit paths in
def run (fallback : (original D buying rental hb hc).FractionalRouting) :
    (original D buying rental hb hc).FractionalRouting :=
  if paths : ∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath ((A : ℝ) * Z) i) then
    solve D buying rental hb hc r A K hr hh hA hK Z paths else fallback

omit paths in
theorem run_approximation
    (support : (original D buying rental hb hc).CostSupport r) (hZ : 0 < Z)
    (fallback f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting, f.cost ≤ g.cost)
    (lower : Z ≤ f.cost) (upper : f.cost ≤ (A : ℝ) * Z) :
    (run D buying rental hb hc r A K hr hh hA hK Z fallback).cost ≤
      ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) * f.cost := by
  have paths := ((original D buying rental hb hc).optimum_restriction ((A : ℝ) * Z)
    f minimum upper).1
  rw [run, dite_eq_left paths]
  exact solve_approximation D buying rental hb hc r A K hr hh hA hK Z paths
    support hZ f minimum lower upper

theorem solve_onGrid :
    ResourceSystem.FractionalRouting.OnGrid (original D buying rental hb hc)
      (boundedDenominator r D.requestCount A K)
      (solve D buying rental hb hc r A K hr hh hA hK Z paths) := by
  letI := paths
  unfold solve
  apply ResourceSystem.fromRestricted_onGrid
  apply ResourceSystem.fromRounded_onGrid
  exact scaledSolve_onGrid D buying rental hb hc r A K hr hh hA hK Z paths

omit paths in
theorem run_onGrid_of_minimum
    (fallback f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting, f.cost ≤ g.cost)
    (upper : f.cost ≤ (A : ℝ) * Z) :
    ResourceSystem.FractionalRouting.OnGrid (original D buying rental hb hc)
      (boundedDenominator r D.requestCount A K)
      (run D buying rental hb hc r A K hr hh hA hK Z fallback) := by
  have paths := ((original D buying rental hb hc).optimum_restriction ((A : ℝ) * Z)
    f minimum upper).1
  rw [run, dite_eq_left paths]
  exact solve_onGrid D buying rental hb hc r A K hr hh hA hK Z paths

theorem solve_sparse (i : Fin D.requestCount) :
    ((solve D buying rental hb hc r A K hr hh hA hK Z paths).flow i).positiveSupport.card ≤
      4 * D.graph.edgeFinset.card + 5 := by
  letI := paths
  unfold solve
  rw [ResourceSystem.fromRestricted_support_card]
  exact scaledSolve_sparse D buying rental hb hc r A K hr hh hA hK Z paths i

omit paths in
theorem run_sparse_of_minimum
    (fallback f : (original D buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original D buying rental hb hc).FractionalRouting, f.cost ≤ g.cost)
    (upper : f.cost ≤ (A : ℝ) * Z) (i : Fin D.requestCount) :
    ((run D buying rental hb hc r A K hr hh hA hK Z fallback).flow i).positiveSupport.card ≤
      4 * D.graph.edgeFinset.card + 5 := by
  have paths := ((original D buying rental hb hc).optimum_restriction ((A : ℝ) * Z)
    f minimum upper).1
  rw [run, dite_eq_left paths]
  exact solve_sparse D buying rental hb hc r A K hr hh hA hK Z paths i

end BuyAtBulkTight.Solver.Sequential.BoundedSparsePreprocessed

#print axioms BuyAtBulkTight.Solver.Sequential.BoundedSparsePreprocessed.scaledSolve_bounds
#print axioms BuyAtBulkTight.Solver.Sequential.BoundedSparsePreprocessed.run_approximation
