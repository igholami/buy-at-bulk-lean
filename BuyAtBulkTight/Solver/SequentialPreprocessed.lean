import BuyAtBulkTight.Solver.SequentialRestrictedSystem

set_option autoImplicit false
/-! Complete bounded-cost preprocessing followed by the actual sequential
graph-flow run. The optimum is used only to prove correctness of the run. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.Preprocessed
variable {V : Type} [Fintype V] {h : ℕ}
local instance preprocessedDecEq : DecidableEq V := Classical.decEq _
local instance preprocessedDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable
variable (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℝ) (rental : Fin h → V → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((graphs i).Path (source i) (target i))]

abbrev original := nodeResourceSystem graphs source target buying rental hb hc

def solve (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) (L : ℝ)
    (paths : ∀ i, Nonempty ((original graphs source target buying rental hb hc).RestrictedPath
      ((h : ℝ)*L) i)) : (original graphs source target buying rental hb hc).FractionalRouting := by
  letI := paths
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  let S := original graphs source target buying rental hb hc
  exact S.fromRestricted ((h : ℝ)*L)
    ((S.restrictedSystem ((h : ℝ)*L)).solveRounded K hv hh hK L
      (RestrictedNodeSystem.roundedOracle graphs source target buying rental hb hc
        ((h : ℝ)*L) (costScale (Fintype.card V) h K) L _
        (denominator_pos hv hh (by omega))))

theorem solve_approximation (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) {L eps : ℝ}
    (hL : 0 < L) (heps : 9*((1 : ℝ)/K) ≤ eps)
    (paths : ∀ i, Nonempty ((original graphs source target buying rental hb hc).RestrictedPath
      ((h : ℝ)*L) i))
    (f : (original graphs source target buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original graphs source target buying rental hb hc).FractionalRouting,
      f.cost ≤ g.cost) (lower : L ≤ f.cost) (upper : f.cost ≤ (h : ℝ)*L) :
    (solve graphs source target buying rental hb hc K hh hK L paths).cost ≤ (1+eps)*f.cost := by
  letI := paths
  let S := original graphs source target buying rental hb hc
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  have avoid := S.optimal_avoids_above ((h : ℝ)*L) f minimum upper
  let f' := S.toRestricted ((h : ℝ)*L) f avoid
  have equal : f'.cost = f.cost := (S.restricted_minimum ((h : ℝ)*L) f minimum avoid).1
  have bounded := (S.restricted_coefficients_bounded ((h : ℝ)*L) (by positivity)).1
  have lower' : L ≤ f'.cost := by rw [equal]; exact lower
  unfold solve
  rw [ResourceSystem.fromRestricted_cost]
  have result := (S.restrictedSystem ((h : ℝ)*L)).solveRounded_approximation K hv hh hK hL heps
    bounded (RestrictedNodeSystem.roundedOracle graphs source target buying rental hb hc
      ((h : ℝ)*L) (costScale (Fintype.card V) h K) L _
      (denominator_pos hv hh (by omega))) f' lower'
  simpa only [equal] using result

/-- This definition inspects the restricted paths and its own flow computation.
It does not take an optimum or a desired accuracy certificate as data. -/
def run (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) (L : ℝ)
    (fallback : (original graphs source target buying rental hb hc).FractionalRouting) :
    (original graphs source target buying rental hb hc).FractionalRouting :=
  if paths : ∀ i, Nonempty ((original graphs source target buying rental hb hc).RestrictedPath
      ((h : ℝ)*L) i) then solve graphs source target buying rental hb hc K hh hK L paths
  else fallback

theorem run_approximation (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) {L eps : ℝ}
    (hL : 0 < L) (heps : 9*((1 : ℝ)/K) ≤ eps)
    (fallback f : (original graphs source target buying rental hb hc).FractionalRouting)
    (minimum : ∀ g : (original graphs source target buying rental hb hc).FractionalRouting,
      f.cost ≤ g.cost) (lower : L ≤ f.cost) (upper : f.cost ≤ (h : ℝ)*L) :
    (run graphs source target buying rental hb hc K hh hK L fallback).cost ≤ (1+eps)*f.cost := by
  have paths := ((original graphs source target buying rental hb hc).optimum_restriction
    ((h : ℝ)*L) f minimum upper).1
  rw [run,dite_eq_left paths]
  exact solve_approximation graphs source target buying rental hb hc K hh hK hL heps paths
    f minimum lower upper

end BuyAtBulkTight.Solver.Sequential.Preprocessed

#print axioms BuyAtBulkTight.Solver.Sequential.Preprocessed.run_approximation
