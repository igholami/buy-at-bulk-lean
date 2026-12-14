import BuyAtBulkTight.Solver.ExecutableNetworkIsomorphism
import BuyAtBulkTight.Solver.ExecutableFinNetworkEncoding

set_option autoImplicit false

/-!
# A proof-side model for an already numbered physical instance

The input instance already has concrete vertex and arc numbers. `model`
interprets those existing numbers in the finite-network API so that its
prescribed encoding is exactly that original instance. The finite-type
equivalences occur only in this denotation and cancel in `model_toInstance`;
there is no program that executes or enumerates them.

`physical` uses the actual input indices directly. The explicit isomorphism
transports the one returned flow into that model, without another solver
call or a claim that two differently numbered executions agree.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableInstanceModel

open MinCostFlow ExecutableNetworkIsomorphism

def vertexOrder (I : Instance) : Fin I.n ≃ Fin I.n :=
  (Fintype.equivFin (Fin I.n)).trans (finCongr (Fintype.card_fin I.n))

def arcOrder (I : Instance) : Fin I.m ≃ Fin I.m :=
  (Fintype.equivFin (Fin I.m)).trans (finCongr (Fintype.card_fin I.m))

def tail (I : Instance) (valid : I.IsValid) (e : Fin I.m) : Fin I.n :=
  ⟨(I.edge e).tail, (valid.1 _ (List.getElem_mem e.isLt)).1⟩

def head (I : Instance) (valid : I.IsValid) (e : Fin I.m) : Fin I.n :=
  ⟨(I.edge e).head, (valid.1 _ (List.getElem_mem e.isLt)).2⟩

def physical (I : Instance) (valid : I.IsValid) : FiniteNetwork (Fin I.n) (Fin I.m) where
  tail := tail I valid
  head := head I valid
  lower := fun e => (I.edge e).lower
  upper := fun e => (I.edge e).upper
  cost := fun e => (I.edge e).cost
  demand := fun v => I.d v.val

def model (I : Instance) (valid : I.IsValid) : FiniteNetwork (Fin I.n) (Fin I.m) where
  tail := fun a => (vertexOrder I).symm (tail I valid (arcOrder I a))
  head := fun a => (vertexOrder I).symm (head I valid (arcOrder I a))
  lower := fun a => (I.edge (arcOrder I a)).lower
  upper := fun a => (I.edge (arcOrder I a)).upper
  cost := fun a => (I.edge (arcOrder I a)).cost
  demand := fun v => I.d (vertexOrder I v).val

theorem vertexOrder_symm_encoded (I : Instance) (v : Fin I.n) :
    (Fintype.equivFin (Fin I.n) ((vertexOrder I).symm v)).val = v.val := by
  change (vertexOrder I ((vertexOrder I).symm v)).val = v.val
  rw [Equiv.apply_symm_apply]

theorem arcOrder_equivFin_symm (I : Instance) (e : Fin (Fintype.card (Fin I.m))) :
    (arcOrder I ((Fintype.equivFin (Fin I.m)).symm e)).val = e.val := by
  change (Fintype.equivFin (Fin I.m) ((Fintype.equivFin (Fin I.m)).symm e)).val = e.val
  rw [Equiv.apply_symm_apply]

theorem vertexOrder_equivFin_symm (I : Instance) (v : Fin (Fintype.card (Fin I.n))) :
    (vertexOrder I ((Fintype.equivFin (Fin I.n)).symm v)).val = v.val := by
  change (Fintype.equivFin (Fin I.n) ((Fintype.equivFin (Fin I.n)).symm v)).val = v.val
  rw [Equiv.apply_symm_apply]

theorem model_edges (I : Instance) (valid : I.IsValid) : (model I valid).toInstance.edges = I.edges := by
  apply List.ext_getElem
  · simp only [FiniteNetwork.toInstance, List.length_ofFn, Instance.m, Fintype.card_fin]
    exact Fintype.card_fin _
  · intro i first second
    let e : Fin (Fintype.card (Fin I.m)) :=
      ⟨i, by simpa only [FiniteNetwork.toInstance, List.length_ofFn] using first⟩
    have sameArc : arcOrder I ((Fintype.equivFin (Fin I.m)).symm e) = (⟨i, second⟩ : Fin I.m) := by
      apply Fin.ext
      exact arcOrder_equivFin_symm I e
    simp only [FiniteNetwork.toInstance, List.getElem_ofFn]
    change (model I valid).edgeData ((Fintype.equivFin (Fin I.m)).symm e) = I.edges[i]
    simp only [FiniteNetwork.edgeData, model, sameArc, vertexOrder_symm_encoded, tail, head, Instance.edge]

theorem model_demands (I : Instance) (valid : I.IsValid) : (model I valid).toInstance.demand = I.demand := by
  apply List.ext_getElem
  · simp only [FiniteNetwork.toInstance, List.length_ofFn, Fintype.card_fin]
    exact valid.2.symm
  · intro i first second
    let v : Fin (Fintype.card (Fin I.n)) :=
      ⟨i, by simpa only [FiniteNetwork.toInstance, List.length_ofFn] using first⟩
    simp only [FiniteNetwork.toInstance, List.getElem_ofFn]
    change I.d (vertexOrder I ((Fintype.equivFin (Fin I.n)).symm v)).val = I.demand[i]
    rw [vertexOrder_equivFin_symm]
    exact List.getD_eq_getElem _ _ second

private theorem instance_ext {I J : Instance}
    (vertices : I.n = J.n) (edges : I.edges = J.edges) (demands : I.demand = J.demand) : I = J := by
  cases I
  cases J
  cases vertices
  cases edges
  cases demands
  rfl

/-- The exact physical instance, including every native index and input
integer, is recovered. No sorting or permutation is performed by a machine. -/
theorem model_toInstance (I : Instance) (valid : I.IsValid) : (model I valid).toInstance = I :=
  instance_ext (by simp only [FiniteNetwork.toInstance_n, Fintype.card_fin])
    (model_edges I valid) (model_demands I valid)

def modelIso (I : Instance) (valid : I.IsValid) : Iso (model I valid) (physical I valid) where
  vertex := vertexOrder I
  arc := arcOrder I
  tail := fun a => by simp only [physical, model, Equiv.apply_symm_apply]
  head := fun a => by simp only [physical, model, Equiv.apply_symm_apply]
  lower := fun _ => rfl
  upper := fun _ => rfl
  cost := fun _ => rfl
  demand := fun _ => rfl

/-- Directly numbered finite networks are interpreted by the same physical
input instance. The actual returned vector is transported through this
explicit isomorphism, not compared with another solver's choice. -/
def nativeIso {n m : ℕ} (N : FiniteNetwork (Fin n) (Fin m)) :
    Iso N (model (ExecutableFinNetworkEncoding.toInstance N) (ExecutableFinNetworkEncoding.valid N)) where
  vertex := (vertexOrder (ExecutableFinNetworkEncoding.toInstance N)).symm
  arc := (ExecutableFinNetworkEncoding.arcEquiv N).trans
    (arcOrder (ExecutableFinNetworkEncoding.toInstance N)).symm
  tail := fun a => by
    simp only [model, Equiv.trans_apply, Equiv.apply_symm_apply]
    congr 1
    apply Fin.ext
    simp only [tail, ExecutableFinNetworkEncoding.edge_arcEquiv, ExecutableFinNetworkEncoding.edgeData]
  head := fun a => by
    simp only [model, Equiv.trans_apply, Equiv.apply_symm_apply]
    congr 1
    apply Fin.ext
    simp only [head, ExecutableFinNetworkEncoding.edge_arcEquiv, ExecutableFinNetworkEncoding.edgeData]
  lower := fun a => by
    simp only [model, Equiv.trans_apply, Equiv.apply_symm_apply,
      ExecutableFinNetworkEncoding.edge_arcEquiv, ExecutableFinNetworkEncoding.edgeData]
  upper := fun a => by
    simp only [model, Equiv.trans_apply, Equiv.apply_symm_apply,
      ExecutableFinNetworkEncoding.edge_arcEquiv, ExecutableFinNetworkEncoding.edgeData]
  cost := fun a => by
    simp only [model, Equiv.trans_apply, Equiv.apply_symm_apply,
      ExecutableFinNetworkEncoding.edge_arcEquiv, ExecutableFinNetworkEncoding.edgeData]
  demand := fun v => by
    change (ExecutableFinNetworkEncoding.toInstance N).d
      ((vertexOrder (ExecutableFinNetworkEncoding.toInstance N))
        ((vertexOrder (ExecutableFinNetworkEncoding.toInstance N)).symm v)).val = N.demand v
    exact (congrArg (fun u : Fin (ExecutableFinNetworkEncoding.toInstance N).n =>
      (ExecutableFinNetworkEncoding.toInstance N).d u.val)
      ((vertexOrder (ExecutableFinNetworkEncoding.toInstance N)).apply_symm_apply v)).trans
        (ExecutableFinNetworkEncoding.demand_eq N v)

/-- This result reinterprets the identified returned array, using the
proved isomorphism; it is not a new optimal-flow selection. -/
def physicalResult (I : Instance) (valid : I.IsValid)
    (result : (model I valid).IntegralFlowResult) : (physical I valid).IntegralFlowResult :=
  (modelIso I valid).transportResult result

theorem physicalResult_flow (I : Instance) (valid : I.IsValid)
    (result : (model I valid).IntegralFlowResult) (a : Fin I.m) :
    (physicalResult I valid result).flow (arcOrder I a) = result.flow a :=
  (modelIso I valid).transportResult_flow result a

end BuyAtBulkTight.Solver.ExecutableInstanceModel

#print axioms BuyAtBulkTight.Solver.ExecutableInstanceModel.model_toInstance
#print axioms BuyAtBulkTight.Solver.ExecutableInstanceModel.physicalResult_flow
