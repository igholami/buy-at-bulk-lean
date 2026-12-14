import BuyAtBulkTight.Solver.CostSupport
import BuyAtBulkTight.Solver.OriginalParameterBounds

/-! The original `n+m` parameter covers all nonzero buying and rental
coefficients, including before and after bounded-cost preprocessing. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction OriginalParameterBounds
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
attribute [local instance] Classical.propDecidable

def paidVertices (D : GraphData) : Finset (NodeReduction.Vertex D) :=
  Finset.univ.image (resourceVertex D)

theorem paidVertices_card (D : GraphData) : (paidVertices D).card = D.resourceCount := by
  simp [paidVertices, Finset.card_image_of_injective, resourceVertex_injective]

theorem system_rental_eq_zero_off_resources (D : GraphData) (i : Fin D.requestCount)
    (v : NodeReduction.Vertex D) (unassigned : ∀ a, resourceVertex D a ≠ v) :
    (system D).rental i v = 0 := by
  change (D.demand i : ℝ) * (nodeCost D D.length v : ℝ) = 0
  simp [nodeCost, unassigned]

/-- Derived from the original graph's injective resource placement. -/
def costSupport (D : GraphData) : (system D).CostSupport (graphSize D) where
  carrier := paidVertices D
  card_le := (paidVertices_card D).le.trans (resourceCount_le_graphSize D)
  buying_off := by
    intro v outside
    apply system_buying_eq_zero_off_resources D v
    intro a equal
    exact outside (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, equal⟩)
  rental_off := by
    intro i v outside
    apply system_rental_eq_zero_off_resources D i v
    intro a equal
    exact outside (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, equal⟩)

theorem graphSize_positive (D : GraphData) (hh : 0 < D.requestCount) : 0 < graphSize D := by
  have hv : 0 < Fintype.card D.Vertex :=
    Fintype.card_pos_iff.mpr ⟨D.source ⟨0, hh⟩⟩
  exact lt_of_lt_of_le hv (vertex_card_le_graphSize D)

end BuyAtBulkTight.Solver.Sequential.GraphBridge

#print axioms BuyAtBulkTight.Solver.Sequential.GraphBridge.costSupport
