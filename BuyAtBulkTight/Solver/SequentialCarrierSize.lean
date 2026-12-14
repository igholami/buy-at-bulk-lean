import BuyAtBulk.Model.NodeReduction.Construction
import BuyAtBulkTight.Solver.SequentialParameters
import BuyAtBulkTight.Solver.SequentialSplitBasics
import Mathlib.Data.Sym.Card

set_option autoImplicit false

/-! Exact sizes of the current mathematical carrier. These formulas keep the
full Sym2 carrier distinct from a sparse original-graph representation. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction

def carrierEquiv (D : GraphData) : NodeReduction.Vertex D ≃
    D.Vertex ⊕ Sym2 D.Vertex ⊕ (Fin D.requestCount × Bool) where
  toFun
    | .original v => .inl v
    | .edge e => .inr (.inl e)
    | .leaf i side => .inr (.inr (i, side))
  invFun
    | .inl v => .original v
    | .inr (.inl e) => .edge e
    | .inr (.inr (i, side)) => .leaf i side
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with v | e | ⟨i, side⟩ <;> rfl

theorem carrier_card (D : GraphData) :
    Fintype.card (NodeReduction.Vertex D) =
      Fintype.card D.Vertex + (Fintype.card D.Vertex + 1).choose 2 + 2 * D.requestCount := by
  rw [Fintype.card_congr (carrierEquiv D)]
  simp [Sym2.card, Nat.add_assoc, Nat.mul_comm]

theorem carrier_positive (D : GraphData) (hh : 0 < D.requestCount) :
    0 < Fintype.card (NodeReduction.Vertex D) := by
  rw [carrier_card]
  omega

theorem actual_grid_denominator (D : GraphData) (K : ℕ) :
    denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K =
      (Fintype.card D.Vertex + (Fintype.card D.Vertex + 1).choose 2 + 2 * D.requestCount) *
        D.requestCount ^ 2 * K ^ 2 := by
  rw [denominator, carrier_card]

theorem split_vertex_card (D : GraphData) :
    Fintype.card (SplitVertex (NodeReduction.Vertex D)) =
      2 * (Fintype.card D.Vertex + (Fintype.card D.Vertex + 1).choose 2 + 2 * D.requestCount) := by
  simp [SplitVertex, carrier_card, Nat.mul_comm]

theorem split_arc_card {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card (SplitArc G) = 2 * Fintype.card V + Fintype.card G.Dart := by
  simp [SplitArc, Nat.mul_comm]

end BuyAtBulkTight.Solver.Sequential.GraphBridge
