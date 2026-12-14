import BuyAtBulkTight.Solver.ExecutableFirstRecordBuilder
import BuyAtBulkTight.Solver.ExecutableActiveGraphLayout
import BuyAtBulkTight.Solver.PerturbedFlowSplit

set_option autoImplicit false

/-!
# The constructed first records are the exact perturbed network encoding

The original records use the same ordered arc list as the first MCF call
and subsequent residual builder. Perturbing their costs and constructing
the numbered source/sink demands gives precisely the canonical field
records of `N.perturbed U`, without an additional permutation or relift.
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace BuyAtBulkTight.Solver.ExecutableFirstInputLayout

open MinCostFlow ExecutableInputLayout ExecutableGraphRecords

def fromEdge (edge : Edge) : ArcRecord :=
  ⟨edge.tail, edge.head, edge.upper.toNat, edge.cost⟩

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

def originalArcs : List ArcRecord := N.toInstance.edges.map fromEdge

theorem originalArcs_length : (originalArcs N).length = N.toInstance.m := by
  simp only [originalArcs, List.length_map, Instance.m]

theorem originalArcs_eq_ofFn :
    originalArcs N = List.ofFn (ExecutableActiveGraphLayout.originalArc N) := by
  symm
  exact List.ofFn_getElem_eq_map N.toInstance.edges fromEdge

theorem input_words (flow : A → ℤ) :
    ExecutableFirstRecordBuilder.inputWords N.toInstance.n (originalArcs N) =
      ExecutableActiveGraph.inputWords N.toInstance.n (ExecutableActiveGraphLayout.items N flow) := by
  rw [originalArcs_eq_ofFn]
  simp only [ExecutableFirstRecordBuilder.inputWords, ExecutableGraphRecords.inputWords,
    ExecutableActiveGraph.inputWords, ExecutableActiveArcArray.inputWords,
    ExecutableActiveGraphLayout.items, List.flatMap, List.map_ofFn, List.length_ofFn, Function.comp_def]

theorem multiplier_eq (U : ℕ) :
    ExecutableFirstRecordBuilder.multiplier U (originalArcs N) = N.perturbationScale U := by
  rw [ExecutableFirstRecordBuilder.multiplier, originalArcs_length, FiniteNetwork.toInstance_m]
  rfl

theorem perturbed_edges (U : ℕ) (zeroLower : ∀ a, N.lower a = 0)
    (nonnegativeUpper : ∀ a, 0 ≤ N.upper a) :
    (N.perturbed U).toInstance.edges.flatMap edgeTokens =
      fieldTokens ((originalArcs N).map
        (ExecutablePerturbedGraphRecords.perturbedArc
          (ExecutableFirstRecordBuilder.multiplier U (originalArcs N)))) := by
  have edges : (N.perturbed U).toInstance.edges = N.toInstance.edges.map
      (fun edge => { edge with cost := (N.perturbationScale U : ℤ) * edge.cost + 1 }) := by
    simp only [FiniteNetwork.toInstance, List.map_ofFn]
    rfl
  rw [edges, multiplier_eq]
  simp only [originalArcs, fieldTokens, List.flatMap_map, List.map_map]
  apply List.flatMap_congr
  intro edge member
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
  simp only [Function.comp_def, edgeTokens, FiniteNetwork.edgeData, fromEdge,
    ExecutablePerturbedGraphRecords.perturbedArc, ArcRecord.fields,
    ExecutableEdgeRecords.edgeFields, ExecutablePerturbedEdgeRecords.perturbedCost,
    zeroLower, Int.toNat_of_nonneg (nonnegativeUpper _)]

theorem numbered_demands (U M : ℕ) (source target : V)
    (requestDemands : ∀ v, N.demand v =
      if v = source then (M : ℤ) else if v = target then -(M : ℤ) else 0) :
    (N.perturbed U).toInstance.demand =
      (List.range' 0 N.toInstance.n).map
        (ExecutableSTDemandRecords.demand (N.vertexEquiv source).val (N.vertexEquiv target).val M) := by
  have indices : List.ofFn (fun v : Fin N.toInstance.n => v.val) = List.range' 0 N.toInstance.n := by
    apply List.ext_getElem
    · simp
    · intro i first second
      simp
  have test (v : Fin N.toInstance.n) (u : V) :
      N.vertexEquiv.symm v = u ↔ v.val = (N.vertexEquiv u).val := by
    constructor
    · intro same
      exact congrArg Fin.val ((N.vertexEquiv.apply_symm_apply v).symm.trans (congrArg N.vertexEquiv same))
    · intro same
      rw [show v = N.vertexEquiv u from Fin.ext same]
      exact N.vertexEquiv.symm_apply_apply u
  have point (v : Fin N.toInstance.n) :
      N.demand (N.vertexEquiv.symm v) =
        ExecutableSTDemandRecords.demand (N.vertexEquiv source).val (N.vertexEquiv target).val M v.val := by
    rw [requestDemands]
    simp only [test, ExecutableSTDemandRecords.demand]
  change List.ofFn (fun v : Fin N.toInstance.n => N.demand (N.vertexEquiv.symm v)) = _
  simp_rw [point]
  rw [← indices, List.map_ofFn]
  rfl

/-- Every field, including the original arc order and signed demands,
is exactly the first solver's prescribed input. -/
theorem record_words (U M : ℕ) (source target : V)
    (zeroLower : ∀ a, N.lower a = 0) (nonnegativeUpper : ∀ a, 0 ≤ N.upper a)
    (requestDemands : ∀ v, N.demand v =
      if v = source then (M : ℤ) else if v = target then -(M : ℤ) else 0) :
    records (instanceTokens (N.perturbed U).toInstance) =
      ExecutableFirstRecordBuilder.recordWords N.toInstance.n
        (N.vertexEquiv source).val (N.vertexEquiv target).val M U (originalArcs N) := by
  have count : (N.perturbed U).toInstance.m = (originalArcs N).length := by
    rw [originalArcs_length]
    simp only [FiniteNetwork.toInstance_m]
  rw [instanceTokens, perturbed_edges N U zeroLower nonnegativeUpper,
    numbered_demands N U M source target requestDemands, count]
  simp only [ExecutableFirstRecordBuilder.recordWords, ExecutablePerturbedGraphRecords.outputWords,
    ExecutableGraphRecords.outputWords, records, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatMap_map, Token.words,
    ExecutableSTDemandRecords.outputWords]
  rfl

end BuyAtBulkTight.Solver.ExecutableFirstInputLayout

namespace BuyAtBulkTight.Solver.Sequential

open ExecutableInputLayout

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance firstInputLayoutDecEq : DecidableEq V := Classical.decEq _
local instance firstInputLayoutDecRel : DecidableRel G.Adj := Classical.decRel _

theorem split_first_record_words {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2) (buying rental : V → ℤ) :
    let N := splitNetwork G M x buying rental s t
    records (instanceTokens (perturbedSplitNetwork G M x buying rental s t).toInstance) =
      ExecutableFirstRecordBuilder.recordWords N.toInstance.n
        (N.vertexEquiv (s, false)).val (N.vertexEquiv (t, true)).val M (2 * M)
        (ExecutableFirstInputLayout.originalArcs N) := by
  apply ExecutableFirstInputLayout.record_words _ (2 * M) M (s, false) (t, true) (fun _ => rfl)
  · intro arc
    exact (splitCapacity_bounds_for_perturbation G hM x grid cap arc).1
  · rintro ⟨vertex, side⟩
    cases side <;> simp [splitNetwork, splitDemand] <;> split_ifs <;> simp_all

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.ExecutableFirstInputLayout.record_words
#print axioms BuyAtBulkTight.Solver.Sequential.split_first_record_words
