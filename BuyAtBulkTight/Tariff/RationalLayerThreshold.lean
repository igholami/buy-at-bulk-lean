import BuyAtBulkTight.Tariff.RationalCopyProportions

/-! Layer usage can be computed by a comparison with the sorted layer value.
No inverse-permutation oracle or rank array is needed. Ties are harmless:
every intervening layer has width zero. -/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.RationalCopies

variable {h : ℕ} (z : Fin h → ℚ)

theorem layerOrder_antitone : Antitone (z ∘ rationalLayerOrder z) := by
  intro i j le
  have bound := descendingOrder_antitone (fun i => (z i : ℝ)) le
  change (z (rationalLayerOrder z j) : ℝ) ≤ (z (rationalLayerOrder z i) : ℝ) at bound
  change z (rationalLayerOrder z j) ≤ z (rationalLayerOrder z i)
  exact_mod_cast bound

theorem at_layer (j : Fin h) : rationalAt z j.val = z (rationalLayerOrder z j) := by
  simp only [rationalAt, dite_eq_left j.isLt]

theorem usage_threshold (i j : Fin h) :
    usage z i (some j) =
      if rationalAt z j.val ≤ z i then rationalWidth z j else 0 := by
  let r := (rationalLayerOrder z).symm i
  have atRank : z (rationalLayerOrder z r) = z i := by simp only [r, Equiv.apply_symm_apply]
  by_cases before : r.val ≤ j.val
  · have lower := layerOrder_antitone z (show r ≤ j from before)
    change z (rationalLayerOrder z j) ≤ z (rationalLayerOrder z r) at lower
    rw [atRank, ← at_layer z j] at lower
    simp only [usage, show ((rationalLayerOrder z).symm i).val ≤ j.val from before,
      ↓reduceIte, lower]
  · have later : j.val+1 < h := by have := r.isLt; omega
    let next : Fin h := ⟨j.val+1, later⟩
    have above := layerOrder_antitone z (show next ≤ r by change j.val+1 ≤ r.val; omega)
    change z (rationalLayerOrder z r) ≤ z (rationalLayerOrder z next) at above
    rw [atRank, ← at_layer z next] at above
    have decreasing := layerOrder_antitone z (show j ≤ next by change j.val ≤ j.val+1; omega)
    change z (rationalLayerOrder z next) ≤ z (rationalLayerOrder z j) at decreasing
    rw [← at_layer z next, ← at_layer z j] at decreasing
    by_cases threshold : rationalAt z j.val ≤ z i
    · have zero : rationalWidth z j = 0 := by
        unfold rationalWidth
        have equal : rationalAt z j.val = rationalAt z (j.val+1) := le_antisymm
          (threshold.trans above) decreasing
        rw [equal, sub_self]
      simp only [usage, show ¬((rationalLayerOrder z).symm i).val ≤ j.val from before,
        ↓reduceIte, threshold, zero, ite_self]
    · simp only [usage, show ¬((rationalLayerOrder z).symm i).val ≤ j.val from before,
        ↓reduceIte, threshold]

theorem proportion_threshold (i j : Fin h) :
    proportion z i (some j) =
      if 0 < z i then
        if rationalAt z j.val ≤ z i then
          (rationalAt z j.val-rationalAt z (j.val+1)) / z i
        else 0
      else 0 := by
  unfold proportion
  rw [usage_threshold]
  by_cases positive : 0 < z i <;> simp only [positive, ↓reduceIte, Option.some_ne_none]
  by_cases threshold : rationalAt z j.val ≤ z i <;>
    simp only [threshold, ↓reduceIte, rationalWidth, zero_div]

theorem proportion_dummy (i : Fin h) :
    proportion z i none = if 0 < z i then 0 else 1 := by
  simp only [proportion, usage, zero_div, ↓reduceIte]

end BuyAtBulkTight.Tariff.RationalCopies

#print axioms BuyAtBulkTight.Tariff.RationalCopies.usage_threshold
#print axioms BuyAtBulkTight.Tariff.RationalCopies.proportion_threshold
