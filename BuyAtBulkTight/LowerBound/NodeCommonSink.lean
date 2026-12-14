import BuyAtBulk.LowerBound.UniformFeasibility
import BuyAtBulk.LowerBound.IntegralBridge
import BuyAtBulk.LowerBound.LogarithmicRatio
import BuyAtBulk.Model.RealizationTransport

/-!
# The elementary node gap with every restriction of Proposition 13

The existing construction sends its unit-demand requests from a common root.
Reversing its undirected paths gives a common sink without changing resource
occurrences, either objective, or the complete path LP. The public theorem
below keeps these graph properties in the same existential statement as the
strict logarithmic gap.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.LowerBound
open BuyAtBulk

namespace NodeCommonSink

/-- Reversing an undirected walk preserves every node and edge resource,
including resources located at its endpoints. -/
theorem walkResources_reverse {V : Type} {G : SimpleGraph V} {s t : V}
    (I : Instance) (location : Fin I.resourceCount → V ⊕ Sym2 V)
    (walk : G.Walk s t) :
    I.walkResources location walk.reverse = I.walkResources location walk := by
  classical
  ext a
  simp only [Instance.walkResources, Finset.mem_filter, Finset.mem_univ, true_and]
  cases located : location a <;>
    simp [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.edges_reverse]

/-- The same incidence LP realizes the graph with every request reversed.
Both soundness and completeness are transported, so no paths are discarded. -/
def reverseRealization (I : Instance) (R : I.GraphRealization) : I.GraphRealization where
  Vertex := R.Vertex
  vertexFintype := R.vertexFintype
  graph := R.graph
  source := R.target
  target := R.source
  location := R.location
  location_injective := R.location_injective
  location_valid := R.location_valid
  path_sound := by
    intro i p allowed
    obtain ⟨walk, simple, resources⟩ := R.path_sound i p allowed
    refine ⟨walk.reverse, ?_, ?_⟩
    · simpa only [SimpleGraph.Walk.support_reverse, List.nodup_reverse] using simple
    · rw [walkResources_reverse]
      exact resources
  path_complete := by
    intro i walk simple
    have reversed_simple : walk.reverse.support.Nodup := by
      simpa only [SimpleGraph.Walk.support_reverse, List.nodup_reverse] using simple
    obtain ⟨p, allowed, resources⟩ := R.path_complete i walk.reverse reversed_simple
    exact ⟨p, allowed, (resources.trans (walkResources_reverse I R.location walk))⟩

end NodeCommonSink

set_option maxHeartbeats 1600000 in
/-- Proposition 13 in the complete original graph-path model: for each
exact request count `h ≥ 2`, a node-only instance with a common sink, unit
demands, and zero lengths has a feasible fractional budget exactly two,
while every integral routing costs strictly more than `log₂(h)/4` times
that budget. Integral feasibility is included explicitly. -/
theorem node_common_sink_gap (h : ℕ) (hh : 2 ≤ h) :
    ∃ D : GraphData,
      D.requestCount = h ∧
      (∀ a, ∃ v, D.location a = Sum.inl v) ∧
      (∃ root, ∀ i, D.target i = root) ∧
      (∀ i, D.demand i = 1) ∧
      (∀ a, D.length a = 0) ∧
      Nonempty D.toInstance.IntegralRouting ∧
      ∃ f : D.toInstance.FractionalSolution,
        D.toInstance.Feasible f ∧
        D.toInstance.buyingCost f + D.toInstance.rentalCost f = 2 ∧
        0 < D.toInstance.buyingCost f + D.toInstance.rentalCost f ∧
        ∀ routing : D.toInstance.IntegralRouting,
          (Real.log h / Real.log 2 / 4) *
              ((D.toInstance.buyingCost f + D.toInstance.rentalCost f : ℚ) : ℝ) <
            ((D.toInstance.integralBuyingCost routing +
              D.toInstance.integralRentalCost routing : ℚ) : ℝ) := by
  classical
  obtain ⟨k, hk, hcount, hratio⟩ := BuyAtBulk.LowerBound.exists_logarithmic_scale h hh
  obtain ⟨request, hsurj⟩ := BuyAtBulk.LowerBound.exists_request_surjection k h hk hcount
  let original := BuyAtBulk.LowerBound.graphData k h request
  let originalFlow := BuyAtBulk.LowerBound.uniformSolution k h request
  have originalFeasible : original.toInstance.Feasible originalFlow :=
    BuyAtBulk.LowerBound.uniform_feasible k h hk request
  let reversed := NodeCommonSink.reverseRealization original.toInstance original.realization
  let D := RealizationTransport.graphData original.toInstance reversed
  let f := RealizationTransport.canonicalSolution original.toInstance reversed
    originalFlow originalFeasible
  have feasible : D.toInstance.Feasible f :=
    RealizationTransport.canonical_feasible original.toInstance reversed originalFlow originalFeasible
  have buying : D.toInstance.buyingCost f = 2 := by
    exact (RealizationTransport.canonical_buyingCost original.toInstance reversed
      originalFlow originalFeasible).trans
        (BuyAtBulk.LowerBound.uniform_buyingCost k h hk request)
  have lengths : ∀ a, D.toInstance.length a = 0 := fun _ => rfl
  have pathLengths : ∀ p, D.toInstance.pathLength p = 0 := by
    intro p
    unfold Instance.pathLength
    exact Finset.sum_eq_zero (fun a _ => lengths a)
  have rental : D.toInstance.rentalCost f = 0 := by
    simp [Instance.rentalCost, Instance.fractionalLength, pathLengths]
  have budget : D.toInstance.buyingCost f + D.toInstance.rentalCost f = 2 := by
    rw [buying, rental, add_zero]
  have routed : Nonempty D.toInstance.IntegralRouting := by
    let paths := RealizationTransport.defaultPath original.toInstance reversed
      originalFlow originalFeasible
    exact ⟨⟨fun i => D.encode i (paths i), fun i => D.allowed_encode i (paths i)⟩⟩
  refine ⟨D, rfl, ?_, ?_, ?_, ?_, routed, f, feasible, budget, ?_, ?_⟩
  · intro a
    exact ⟨BuyAtBulk.LowerBound.Vertex.paid a, rfl⟩
  · exact ⟨BuyAtBulk.LowerBound.Vertex.root, fun _ => rfl⟩
  · intro i
    rfl
  · intro a
    rfl
  · rw [budget]
    norm_num
  · intro routing
    obtain ⟨oldRouting, _, buyingEq, rentalEq⟩ :=
      RealizationTransport.project_routing original.toInstance reversed routing
    have lower := BuyAtBulk.LowerBound.integralBuyingCost_lower k h hk request hsurj oldRouting
    have lowerReal : (k : ℝ) + 1 ≤ (original.toInstance.integralBuyingCost oldRouting : ℝ) := by
      exact_mod_cast lower
    have oldLengths : ∀ a, original.toInstance.length a = 0 := fun _ => rfl
    have oldPathLengths : ∀ p, original.toInstance.pathLength p = 0 := by
      intro p
      unfold Instance.pathLength
      exact Finset.sum_eq_zero (fun a _ => oldLengths a)
    have oldRental : original.toInstance.integralRentalCost oldRouting = 0 := by
      simp [Instance.integralRentalCost, oldPathLengths]
    rw [budget, ← buyingEq, ← rentalEq, oldRental, add_zero]
    norm_num only [Rat.cast_ofNat]
    rw [Real.logb] at hratio
    nlinarith only [hratio, lowerReal]

#print axioms NodeCommonSink.walkResources_reverse
#print axioms NodeCommonSink.reverseRealization
#print axioms node_common_sink_gap

end BuyAtBulkTight.LowerBound
