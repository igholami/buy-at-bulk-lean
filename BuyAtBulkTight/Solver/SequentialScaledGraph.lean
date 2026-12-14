import BuyAtBulkTight.Solver.SequentialScaling
import BuyAtBulkTight.Solver.SequentialUnconditional

set_option autoImplicit false
/-! The actual graph excess-flow oracle discharges bounded-cost scaling. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
variable {V : Type} [Fintype V] {h : ℕ}
local instance scaledGraphDecEq : DecidableEq V := Classical.decEq _
local instance scaledGraphDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℝ) (rental : Fin h → V → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((graphs i).Path (source i) (target i))]

def integerCoefficient (Q : ℕ) (L a : ℝ) : ℤ := ⌈(Q : ℝ)*a/L⌉₊

theorem integerCoefficient_nonneg (Q : ℕ) (L a : ℝ) :
    0 ≤ integerCoefficient Q L a := by unfold integerCoefficient; positivity

theorem rounded_node_system (Q : ℕ) (L : ℝ) :
    (nodeResourceSystem graphs source target buying rental hb hc).rounded Q L =
      graphResourceSystem graphs source target (fun v => integerCoefficient Q L (buying v))
        (fun i v => integerCoefficient Q L (rental i v))
        (fun v => integerCoefficient_nonneg Q L (buying v))
        (fun i v => integerCoefficient_nonneg Q L (rental i v)) := by
  unfold ResourceSystem.rounded nodeResourceSystem graphResourceSystem
  simp only [integerCoefficient,roundedCoefficient,Function.comp_def,Int.cast_natCast]

def roundedGraphOracle (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ((nodeResourceSystem graphs source target buying rental hb hc).rounded Q L).ExcessOracle M := by
  rw [rounded_node_system graphs source target buying rental hb hc Q L]
  exact graphExcessOracle graphs source target _ _
    (fun v => integerCoefficient_nonneg Q L (buying v))
    (fun i v => integerCoefficient_nonneg Q L (rental i v)) M hM

/-- A complete finite sequential run on real-priced graph paths; the integer
flow computations and the return to the original objective are constructed. -/
def graphSolveRounded (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) (L : ℝ) :
    (nodeResourceSystem graphs source target buying rental hb hc).FractionalRouting := by
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  exact (nodeResourceSystem graphs source target buying rental hb hc).solveRounded K hv hh hK L
    (roundedGraphOracle graphs source target buying rental hb hc (costScale (Fintype.card V) h K) L
      _ (denominator_pos hv hh (by omega)))

theorem graphSolveRounded_approximation (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K)
    {L eps : ℝ} (hL : 0 < L) (heps : 9*((1 : ℝ)/K) ≤ eps)
    (bound : ∀ v, buying v ≤ (h : ℝ)*L)
    (f : (nodeResourceSystem graphs source target buying rental hb hc).FractionalRouting)
    (lower : L ≤ f.cost) :
    (graphSolveRounded graphs source target buying rental hb hc K hh hK L).cost ≤
      (1+eps)*f.cost := by
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  exact (nodeResourceSystem graphs source target buying rental hb hc).solveRounded_approximation
    K hv hh hK hL heps bound _ f lower

theorem graphSolveRounded_accuracy {eps L : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hh : 0 < h) (hL : 0 < L) (bound : ∀ v, buying v ≤ (h : ℝ)*L)
    (f : (nodeResourceSystem graphs source target buying rental hb hc).FractionalRouting)
    (lower : L ≤ f.cost) :
    (graphSolveRounded graphs source target buying rental hb hc (accuracyReciprocal eps)
      hh (accuracyReciprocal_ge heps heps1) L).cost ≤ (1+eps)*f.cost :=
  graphSolveRounded_approximation graphs source target buying rental hb hc _ hh
    (accuracyReciprocal_ge heps heps1) hL (accuracyReciprocal_accuracy heps heps1) bound f lower

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.roundedGraphOracle
#print axioms BuyAtBulkTight.Solver.Sequential.graphSolveRounded_accuracy
