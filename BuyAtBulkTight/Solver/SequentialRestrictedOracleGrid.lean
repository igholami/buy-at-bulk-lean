import BuyAtBulkTight.Solver.SequentialRestrictedSystem
import BuyAtBulkTight.Solver.SequentialRoutingGrid

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
Exact denominator preservation for the actual rounded and restricted graph
oracles. The witnesses belong to the same grid M as the input openings; no
replacement of the selected oracle output by another rational flow is used.
-/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential

namespace ResourceSystem
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

/-- Transporting an oracle along equality of its entire resource systems
retains the grid of its actual selected path masses. -/
theorem oracle_grid_mpr {S T : ResourceSystem R h P} {M : ℕ}
    (same : S = T) (typeEquality : S.ExcessOracle M = T.ExcessOracle M)
    (oracle : T.ExcessOracle M) (grid : ExcessOracle.GridValued T M oracle) :
    ExcessOracle.GridValued S M (typeEquality.mpr oracle) := by
  cases same
  exact grid

end ResourceSystem

variable {V : Type} [Fintype V] {h : ℕ}
local instance restrictedOracleGridDecEq : DecidableEq V := Classical.decEq _
local instance restrictedOracleGridDecRel (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _
attribute [local instance] Classical.propDecidable

section Rounded
variable (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℝ) (rental : Fin h → V → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((graphs i).Path (source i) (target i))]

theorem roundedGraphOracle_grid (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.GridValued
      ((nodeResourceSystem graphs source target buying rental hb hc).rounded Q L) M
      (roundedGraphOracle graphs source target buying rental hb hc Q L M hM) := by
  unfold roundedGraphOracle
  apply ResourceSystem.oracle_grid_mpr
    (rounded_node_system graphs source target buying rental hb hc Q L)
  intro i x grid bounds p
  exact graphExcessOracle_flow_grid graphs source target
    (fun v => integerCoefficient Q L (buying v))
    (fun i v => integerCoefficient Q L (rental i v))
    (fun v => integerCoefficient_nonneg Q L (buying v))
    (fun i v => integerCoefficient_nonneg Q L (rental i v)) M hM i x grid bounds p

end Rounded

namespace RestrictedNodeSystem
variable (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℝ) (rental : Fin h → V → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v) (B : ℝ)
  [∀ i, Nonempty ((original graphs source target buying rental hb hc).RestrictedPath B i)]

theorem roundedOracle_grid (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.GridValued
      (((original graphs source target buying rental hb hc).restrictedSystem B).rounded Q L) M
      (roundedOracle graphs source target buying rental hb hc B Q L M hM) := by
  letI : ∀ i, Nonempty
      ((retainedGraphs graphs buying rental B i).Path (source i) (target i)) :=
    retained_path_nonempty graphs source target buying rental hb hc B
  unfold roundedOracle
  apply ResourceSystem.oracle_grid_mpr
    (rounded_restricted_eq_reindex graphs source target buying rental hb hc B Q L)
  apply ResourceSystem.reindexOracle_grid
  exact roundedGraphOracle_grid (retainedGraphs graphs buying rental B) source target
    ((original graphs source target buying rental hb hc).restrictedSystem B).buying
    ((original graphs source target buying rental hb hc).restrictedSystem B).rental
    ((original graphs source target buying rental hb hc).restrictedSystem B).buying_nonneg
    ((original graphs source target buying rental hb hc).restrictedSystem B).rental_nonneg
    Q L M hM

end RestrictedNodeSystem

#print axioms roundedGraphOracle_grid
#print axioms RestrictedNodeSystem.roundedOracle_grid

end BuyAtBulkTight.Solver.Sequential
