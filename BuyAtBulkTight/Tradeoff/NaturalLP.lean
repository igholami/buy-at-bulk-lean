import BuyAtBulkTight.Tradeoff.FullTheorems
import BuyAtBulkTight.Rounding.GraphSupport

set_option autoImplicit false

/-! The buying--length tradeoff for the original natural node-and-edge
path LP, with exact positive-flow support and zero-length guarantees. -/

noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulk GraphBridge
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

theorem natural_lp_tradeoff (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) (t : ℕ) (ht : 0 < t) :
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D f routing ∧
      (D.toInstance.integralBuyingCost routing : ℝ) ≤
        4800 * t * (D.requestCount : ℝ) ^ (1 / (t : ℝ)) * D.toInstance.buyingCost f ∧
      (∀ i, (D.toInstance.pathLength (routing.path i) : ℝ) ≤
        3000 * t * D.toInstance.fractionalLength f i) ∧
      ∀ i, D.toInstance.fractionalLength f i = 0 → D.toInstance.pathLength (routing.path i) = 0 := by
  obtain ⟨out, hs, hbuy, hlength, hzero⟩ := supported_tradeoff_rounding (nodeInput D f hf) hh t ht
  refine ⟨projectOutput D f hf out, projectOutput_sourceSupported D f hf out hs, ?_, ?_, ?_⟩
  · apply (projectOutput_buying D f hf out).trans
    simpa only [nodeInput_buying] using hbuy
  · intro i
    rw [projectOutput_length]
    simpa only [nodeInput_length] using hlength i
  · intro i hi
    have hn : (nodeInput D f hf).fractionalLength i = 0 := by simp [hi]
    have ho := projectOutput_length D f hf out i
    rw [hzero i hn] at ho
    exact_mod_cast ho

#print axioms natural_lp_tradeoff

end BuyAtBulkTight.Rounding
