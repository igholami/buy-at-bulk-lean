import BuyAtBulkTight.Tariff.LayerPipelineInput

/-! Exact output and retained headers of the real sorting body on the
padded pipeline input. The zero sentinel is read from the same memory. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline
open OAI.Optimization.LinearProgramming RAM RAM.Block

theorem sorted_body {h : ℕ} (z : Fin h → ℚ) :
    ∃ cost final, Eval (Bounded (inputBits z)) MaxScan.sortBody (memory z) cost final ∧
      cost+1 ≤ MaxScan.sortBudget h ∧ final.index 10 = h ∧
      final.index 11 = 6 ∧ final.index 13 = 6+h ∧
      (∀ i : Fin h, final.data (6+i.val) = z i) ∧
      (∀ k, k ≤ h → final.data (6+h+k) = rationalAt z k) := by
  obtain ⟨cost, final, run, count, inv⟩ := MaxScan.sortBody_correct (sortTable z)
  obtain ⟨values, frame, _⟩ := inv.finished
  obtain ⟨state, done, mem⟩ := inv
  refine ⟨cost, final, run, count, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mem.parameters 10 (by decide) (by decide)).trans (sortTable z).size
  · exact (mem.parameters 11 (by decide) (by decide)).trans (sortTable z).source_header
  · exact (mem.parameters 13 (by decide) (by decide)).trans (sortTable z).output_header
  · intro i
    exact (frame _ (by omega) (Or.inl (by have := i.isLt; omega))).trans (memory_value z i)
  · intro k within
    by_cases less : k < h
    · exact values ⟨k,less⟩
    · have equal : k = h := by omega
      subst k
      rw [frame _ (by omega) (Or.inr le_rfl), memory_zero z _ (by omega)]
      simp only [rationalAt, lt_self_iff_false, ↓reduceDIte]

end BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline
