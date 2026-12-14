import BuyAtBulkTight.Rounding.NodeLPBridge
import BuyAtBulkTight.Rounding.OutputModel
import BuyAtBulk.Model.NodeReduction
import BuyAtBulk.Model.NodeReduction.NodeRoutes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Exact transport from the complete natural LP on original node and
edge resources to the finite node-path input used by the new rounder. -/
noncomputable section
namespace BuyAtBulkTight.Rounding.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction
open scoped BigOperators
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

def liftSolution (D : GraphData) (f : D.toInstance.FractionalSolution) :
    (reduced D).toInstance.FractionalSolution :=
  transportFractional D.toInstance _ (reduced D).toInstance.allowed
    (reduced D).toInstance.uses (liftCode D) f

theorem liftSolution_feasible (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) : (reduced D).toInstance.Feasible (liftSolution D f) :=
  transport_feasible D.toInstance _ (reduced D).toInstance.allowed
    (reduced D).toInstance.uses (liftCode D) (liftCode_allowed D) (liftCode_uses D) f hf

theorem liftSolution_buying (D : GraphData) (f : D.toInstance.FractionalSolution) :
    (reduced D).toInstance.buyingCost (liftSolution D f) = D.toInstance.buyingCost f := rfl

theorem liftSolution_length (D : GraphData) (f : D.toInstance.FractionalSolution)
    (i : Fin D.requestCount) :
    (reduced D).toInstance.fractionalLength (liftSolution D f) i = D.toInstance.fractionalLength f i := by
  have hw := weighted_pushflow (liftCode D) (f.flow i) ((reduced D).toInstance.pathLength)
  change (∑ q, (reduced D).toInstance.pathLength q *
    pushflow (liftCode D) (f.flow i) q) = _
  rw [hw]
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  change (∑ a ∈ (reduced D).toInstance.uses (liftCode D p), D.length a) =
    ∑ a ∈ D.toInstance.uses p, D.length a
  rw [liftCode_uses]

def nodeInput (D : GraphData) (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :=
  ofNodeLP (toNodeLP D (liftSolution D f) (liftSolution_feasible D f hf))

@[simp] theorem nodeInput_buying (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) :
    (nodeInput D f hf).buyingBudget = (D.toInstance.buyingCost f : ℝ) := by
  rw [nodeInput,ofNodeLP_buyingBudget,toNodeLP_buyingBudget,liftSolution_buying]

@[simp] theorem nodeInput_length (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) :
    (nodeInput D f hf).fractionalLength i = (D.toInstance.fractionalLength f i : ℝ) := by
  rw [nodeInput,ofNodeLP_fractionalLength,toNodeLP_fractionalLength,liftSolution_length]

@[simp] theorem nodeInput_rental (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) :
    fractionalRental (nodeInput D f hf) (fun i => (D.demand i : ℝ)) = (D.toInstance.rentalCost f : ℝ) := by
  simp only [fractionalRental,nodeInput_length,Instance.rentalCost,Rat.cast_sum,Rat.cast_mul]

def projectOutput (D : GraphData) (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (out : IntegralOutput (nodeInput D f hf)) : D.toInstance.IntegralRouting :=
  transportIntegral (reduced D).toInstance _ D.toInstance.allowed D.toInstance.uses
    (projectCode D) (projectCode_allowed D) (encodeRoutes D out.path)

theorem projectOutput_buying (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (out : IntegralOutput (nodeInput D f hf)) :
    (D.toInstance.integralBuyingCost (projectOutput D f hf out) : ℝ) ≤ out.buying := by
  have hproject := transport_integralBuyingCost (reduced D).toInstance _
    D.toInstance.allowed D.toInstance.uses (projectCode D) (projectCode_allowed D)
    (projectCode_uses D) (encodeRoutes D out.path)
  change D.toInstance.integralBuyingCost (projectOutput D f hf out) = _ at hproject
  rw [hproject]
  have h := encodeRoutes_buying_le D out.path out.bought (by
    intro i v hv
    exact out.supported i v (List.mem_toFinset.mp hv))
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  simpa [UpperBound.nodeBuying,IntegralOutput.buying,nodeInput,ofNodeLP,toNodeLP] using hc

theorem projectOutput_length (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (out : IntegralOutput (nodeInput D f hf)) (i : Fin D.requestCount) :
    (D.toInstance.pathLength ((projectOutput D f hf out).path i) : ℝ) =
      walkCost (nodeInput D f hf).length (out.path i).val := by
  have h : D.toInstance.pathLength ((projectOutput D f hf out).path i) =
      NodeMetric.walkWeight (graph D) (nodeCost D D.length) (out.path i).val := by
    change D.toInstance.pathLength (projectCode D ((reduced D).encode i (out.path i))) = _
    rw [Instance.pathLength,projectCode_uses]
    exact (nodeCost_pathLength D i (out.path i)).symm
  rw [h]
  exact (cast_pathWeight (nodeCost D D.length) (out.path i)).symm

theorem projectOutput_rental (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (out : IntegralOutput (nodeInput D f hf)) :
    (D.toInstance.integralRentalCost (projectOutput D f hf out) : ℝ) =
      out.rental (fun i => (D.demand i : ℝ)) := by
  simp only [Instance.integralRentalCost,Rat.cast_sum,Rat.cast_mul,projectOutput_length]
  rfl

#print axioms nodeInput
#print axioms projectOutput_buying
#print axioms projectOutput_length

end BuyAtBulkTight.Rounding.GraphBridge
