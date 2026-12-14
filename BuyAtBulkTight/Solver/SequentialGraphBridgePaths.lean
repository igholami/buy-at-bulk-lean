import BuyAtBulkTight.Solver.SequentialGraphModel
import BuyAtBulkTight.Solver.SequentialNaturalLP
import BuyAtBulkTight.Solver.SequentialFlowTransport
import BuyAtBulk.Model.NodeReduction
import BuyAtBulk.Model.NodeReduction.NodeLPCosts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Complete actual path maps between original allowed codes and subdivision
paths. Both old vertices and old edges retain their exact resource identities. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction
open scoped BigOperators
local instance bridgeNodeDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) :=
  Classical.decEq _
local instance bridgeNodeDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj :=
  Classical.decRel _
local instance bridgeOriginalDecEq (D : GraphData) : DecidableEq D.Vertex := Classical.decEq _
local instance bridgeOriginalDecRel (D : GraphData) : DecidableRel D.graph.Adj := Classical.decRel _

def encodeAllowed (D : GraphData) (i : Fin D.requestCount)
    (p : D.graph.Path (D.source i) (D.target i)) : NaturalLP.Allowed D.toInstance i :=
  ⟨D.encode i p, D.allowed_encode i p⟩

theorem encodeAllowed_bijective (D : GraphData) (i : Fin D.requestCount) :
    Function.Bijective (encodeAllowed D i) := by
  constructor
  · intro p q hpq
    have codes := congrArg Subtype.val hpq
    have tags := congrArg D.decode codes
    simp only [encodeAllowed, GraphData.decode_encode] at tags
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using tags
  · intro q
    have hi : (D.decode q.val).1 = i := by
      simpa only [GraphData.toInstance, decide_eq_true_eq] using q.property
    generalize htag : D.decode q.val = tag at hi
    rcases tag with ⟨j, p⟩
    dsimp only at hi
    subst j
    refine ⟨p, Subtype.ext ?_⟩
    apply D.decode.injective
    simpa only [encodeAllowed, GraphData.decode_encode] using htag.symm

def allowedPathEquiv (D : GraphData) (i : Fin D.requestCount) :
    D.graph.Path (D.source i) (D.target i) ≃ NaturalLP.Allowed D.toInstance i :=
  Equiv.ofBijective (encodeAllowed D i) (encodeAllowed_bijective D i)

@[simp] theorem allowedPathEquiv_val (D : GraphData) (i : Fin D.requestCount)
    (p : D.graph.Path (D.source i) (D.target i)) :
    (allowedPathEquiv D i p).val = D.encode i p := rfl

theorem allowedPathEquiv_symm_uses (D : GraphData) (i : Fin D.requestCount)
    (q : NaturalLP.Allowed D.toInstance i) :
    D.pathResources ⟨i, (allowedPathEquiv D i).symm q⟩ = D.toInstance.uses q.val := by
  have h := congrArg (fun q : NaturalLP.Allowed D.toInstance i => D.toInstance.uses q.val)
    ((allowedPathEquiv D i).apply_symm_apply q)
  simpa only [allowedPathEquiv_val, GraphData.uses_encode, GraphData.decode_encode] using h

abbrev NodePath (D : GraphData) (i : Fin D.requestCount) :=
  (NodeReduction.graph D).Path (.leaf i false) (.leaf i true)

def liftAllowed (D : GraphData) (i : Fin D.requestCount)
    (q : NaturalLP.Allowed D.toInstance i) : NodePath D i :=
  liftPath D i ((allowedPathEquiv D i).symm q)

def projectAllowed (D : GraphData) (i : Fin D.requestCount) (p : NodePath D i) :
    NaturalLP.Allowed D.toInstance i := allowedPathEquiv D i (projectPath D i p)

theorem liftAllowed_resource (D : GraphData) (i : Fin D.requestCount)
    (q : NaturalLP.Allowed D.toInstance i) (a : Fin D.resourceCount) :
    resourceVertex D a ∈ (liftAllowed D i q).val.support ↔ a ∈ D.toInstance.uses q.val := by
  change resourceVertex D a ∈ (liftPath D i ((allowedPathEquiv D i).symm q)).val.support ↔ _
  rw [← reduced_resource_mem, liftPath_resources, allowedPathEquiv_symm_uses]

theorem projectAllowed_resource (D : GraphData) (i : Fin D.requestCount)
    (p : NodePath D i) (a : Fin D.resourceCount) :
    a ∈ D.toInstance.uses (projectAllowed D i p).val ↔ resourceVertex D a ∈ p.val.support := by
  simp only [projectAllowed, allowedPathEquiv_val, GraphData.uses_encode,
    GraphData.decode_encode, projectPath_resources]
  exact reduced_resource_mem D i p a

end BuyAtBulkTight.Solver.Sequential.GraphBridge
