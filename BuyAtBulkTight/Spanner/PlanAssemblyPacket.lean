import BuyAtBulkTight.Spanner.PlanAssembly
import BuyAtBulkTight.Spanner.PacketLayer

set_option autoImplicit false

/-! Concrete geometric layers provide every input to the finite packet queue. -/

namespace BuyAtBulkTight.Spanner
noncomputable section
namespace TreeFamily.GeometricLayerData
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C}
  {bucket : Finset (Fin F.count)} {cluster : C → K} {price : C → ℝ}
  {hp : ∀ c, 0 ≤ price c} {root : K} {d : ℕ}
  (D : F.GeometricLayerData bucket cluster price hp root d)

def packetLayer : PacketLayer (F.clusterLinkSystem cluster)
    D.ordinaryCount D.exceptionalCount D.previousCount where
  plans := D.plans
  previousNode i := (D.previous i).val
  planTarget := D.planTarget
  planTarget_eq := D.plans_exitTarget
  exceptionalNode i := (D.exceptional i).val
  exceptionalTarget := D.exceptionalTarget
  exceptionalExit := D.exceptionalWalk
  exceptional_short i := (D.exceptionalWalk_length i).le
  preselected := D.preselected
  plan_preselected := Finset.Subset.refl _
  exceptional_supported := D.exceptionalWalk_supported

@[simp] theorem packetLayer_node (i : Fin D.ordinaryCount ⊕ Fin D.exceptionalCount) :
    D.packetLayer.node i = (D.layerIndexEquiv i).val := by
  cases i <;> rfl

@[simp] theorem packetLayer_previous (i : Fin D.previousCount) :
    D.packetLayer.previousNode i = (D.previous i).val := rfl

#print axioms packetLayer

end TreeFamily.GeometricLayerData
end
end BuyAtBulkTight.Spanner
