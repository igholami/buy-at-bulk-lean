import BuyAtBulkTight.Solver.SequentialOracleConstruction
import BuyAtBulkTight.Solver.SequentialSolver

set_option autoImplicit false

/-! Unconditional sequential fractional optimization on complete graph path
systems. No oracle is supplied by the caller. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
variable {V : Type} [Fintype V] {h : ℕ}
local instance sequentialFinalDecEq : DecidableEq V := Classical.decEq _
local instance sequentialFinalDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℤ) (rental : Fin h → V → ℤ)
  (hb : ∀ v, 0 ≤ buying v) (ha : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((graphs i).Path (source i) (target i))]

def graphSolve (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) :
    (graphResourceSystem graphs source target buying rental hb ha).FractionalRouting := by
  have hr : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  exact (graphResourceSystem graphs source target buying rental hb ha).solve K hr hh hK
    (graphExcessOracle graphs source target buying rental hb ha _ (denominator_pos hr hh (by omega)))

theorem graphSolve_approximation (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K)
    (Q : ℝ) (hQ : 0 ≤ Q) (bound : ∀ v, (buying v : ℝ) ≤ (h : ℝ)*Q)
    (f : (graphResourceSystem graphs source target buying rental hb ha).FractionalRouting)
    (lower : Q ≤ f.cost) :
    (graphSolve graphs source target buying rental hb ha K hh hK).cost ≤
      (1+6*((1 : ℝ)/K))*f.cost := by
  have hr : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  exact (graphResourceSystem graphs source target buying rental hb ha).solve_approximation K hr hh hK
    (graphExcessOracle graphs source target buying rental hb ha _ (denominator_pos hr hh (by omega)))
    Q hQ bound f lower

theorem graphSolve_flow_rational (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K)
    (i : Fin h) (p : (graphs i).Path (source i) (target i)) :
    ∃ q : ℚ, ((graphSolve graphs source target buying rental hb ha K hh hK).flow i).mass p = q := by
  unfold graphSolve
  rw [ResourceSystem.solve_eq_bestCandidate]
  have hr : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  let S := graphResourceSystem graphs source target buying rental hb ha
  let c := parameters (Fintype.card V) h K hr hh hK
  let oracle := graphExcessOracle graphs source target buying rental hb ha _ c.positive
  let T := sweepCount c.denominator K
  have hT : 0 < T := sweepCount_pos c.positive (by omega)
  let index := S.bestIndex c oracle hh T hT
  let state := S.openingAt c oracle index i.val
  exact graphExcessOracle_flow_rational graphs source target buying rental hb ha c.denominator c.positive
    i state.value state.grid (state.bounded c) p

theorem graphSolve_flow_grid (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K)
    (i : Fin h) (p : (graphs i).Path (source i) (target i)) :
    OnGrid (denominator (Fintype.card V) h K)
      (((graphSolve graphs source target buying rental hb ha K hh hK).flow i).mass p) := by
  unfold graphSolve
  rw [ResourceSystem.solve_eq_bestCandidate]
  have hr : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  let S := graphResourceSystem graphs source target buying rental hb ha
  let c := parameters (Fintype.card V) h K hr hh hK
  let oracle := graphExcessOracle graphs source target buying rental hb ha _ c.positive
  let T := sweepCount c.denominator K
  have hT : 0 < T := sweepCount_pos c.positive (by omega)
  let index := S.bestIndex c oracle hh T hT
  let state := S.openingAt c oracle index i.val
  exact graphExcessOracle_flow_grid graphs source target buying rental hb ha c.denominator c.positive
    i state.value state.grid (state.bounded c) p

theorem graphSolve_flow_sparse (K : ℕ) (hh : 0 < h) (hK : 4 ≤ K) (i : Fin h) :
    (Finset.univ.filter fun p =>
      ((graphSolve graphs source target buying rental hb ha K hh hK).flow i).mass p ≠ 0).card ≤
        Fintype.card (graphs i).Dart+1 := by
  unfold graphSolve
  rw [ResourceSystem.solve_eq_bestCandidate]
  have hr : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨source ⟨0,hh⟩⟩
  let S := graphResourceSystem graphs source target buying rental hb ha
  let c := parameters (Fintype.card V) h K hr hh hK
  let oracle := graphExcessOracle graphs source target buying rental hb ha _ c.positive
  let T := sweepCount c.denominator K
  have hT : 0 < T := sweepCount_pos c.positive (by omega)
  let index := S.bestIndex c oracle hh T hT
  let state := S.openingAt c oracle index i.val
  exact graphExcessOracle_flow_sparse graphs source target buying rental hb ha c.denominator c.positive
    i state.value state.grid (state.bounded c)

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.graphSolve_approximation
#print axioms BuyAtBulkTight.Solver.Sequential.graphSolve_flow_rational
#print axioms BuyAtBulkTight.Solver.Sequential.graphSolve_flow_grid
#print axioms BuyAtBulkTight.Solver.Sequential.graphSolve_flow_sparse
