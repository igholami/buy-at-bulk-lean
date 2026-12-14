import BuyAtBulkTight.Solver.SequentialPreprocessed
import BuyAtBulkTight.Solver.SequentialRestrictedOracleGrid

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.Preprocessed
variable {V : Type} [Fintype V] {h : ℕ}
local instance preprocessedGridDecEq : DecidableEq V := Classical.decEq _
local instance preprocessedGridDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable
variable (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℝ) (rental : Fin h → V → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((graphs i).Path (source i) (target i))]

theorem solve_onGrid (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) (L : ℝ)
    (paths : ∀ i, Nonempty ((original graphs source target buying rental hb hc).RestrictedPath
      ((h : ℝ)*L) i)) :
    ResourceSystem.FractionalRouting.OnGrid (original graphs source target buying rental hb hc)
      (denominator (Fintype.card V) h K)
      (solve graphs source target buying rental hb hc K hh hK L paths) := by
  letI := paths
  unfold solve
  apply ResourceSystem.fromRestricted_onGrid
  apply ResourceSystem.fromRounded_onGrid
  apply ResourceSystem.solve_onGrid
  exact RestrictedNodeSystem.roundedOracle_grid graphs source target buying rental hb hc
    ((h : ℝ)*L) _ L _ _

theorem run_onGrid_of_minimum (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) (L : ℝ)
    (fallback f : (original graphs source target buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original graphs source target buying rental hb hc).FractionalRouting,
      f.cost ≤ g.cost) (upper : f.cost ≤ (h : ℝ)*L) :
    ResourceSystem.FractionalRouting.OnGrid (original graphs source target buying rental hb hc)
      (denominator (Fintype.card V) h K)
      (run graphs source target buying rental hb hc K hh hK L fallback) := by
  have paths := ((original graphs source target buying rental hb hc).optimum_restriction
    ((h : ℝ)*L) f minimum upper).1
  rw [run,dite_eq_left paths]
  exact solve_onGrid graphs source target buying rental hb hc K hh hK L paths

end BuyAtBulkTight.Solver.Sequential.Preprocessed

#print axioms BuyAtBulkTight.Solver.Sequential.Preprocessed.run_onGrid_of_minimum
