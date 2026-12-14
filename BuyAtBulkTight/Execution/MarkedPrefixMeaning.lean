import BuyAtBulkTight.Execution.MarkedPrefixMachine

/-!
# The actual returned prefix describes the paper's marks

The primitive executes on normalized integer prices. This refinement derives
its arithmetic bounds from the original nonnegative rational prices and proves
that taking its returned length from the unchanged input array gives exactly
the paper's real-valued marked prefix.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep BuyAtBulkTight.Packing

structure RationalMarkedInput where
  prices : List Fraction
  path : List Nat
  threshold : Fraction
  valid : ∀ v ∈ path, v < prices.length

def RationalMarkedInput.integerInput (input : RationalMarkedInput) : List Nat × List Nat × Nat × Nat :=
  (scaledList input.prices, input.path, input.threshold.numerator * commonDenominator input.prices,
    input.threshold.denominator)

def rationalMarkedPrefixSpec (w : Nat) : Spec RationalMarkedInput where
  pre := fun input args => ⨆ (p : Nat) (source : Nat),
    ⌜args = [p, source, input.path.length, input.threshold.numerator * commonDenominator input.prices,
        input.threshold.denominator] ∧ source + input.path.length < 2 ^ w ∧
      markedPrefixWordSize input.prices input.threshold input.path ≤ w⌝ *
      Assn.list p (scaledList input.prices) * Assn.list source input.path
  post := fun input args kept => ⨆ (p : Nat) (source : Nat),
    ⌜args = [p, source, input.path.length, input.threshold.numerator * commonDenominator input.prices,
        input.threshold.denominator] ∧ kept ≤ input.path.length ∧
      input.path.take kept = thresholdPrefix (fun v => ((input.prices.getD v default).value : ℝ))
        (input.threshold.value : ℝ) input.path⌝ *
      Assn.list p (scaledList input.prices) * Assn.list source input.path

theorem rationalMarkedPrefixProgram_meets (w : Nat) :
    Meets w markedPrefixProgram 0 ((rationalMarkedPrefixSpec w).withCost
      fun input _ => 80 * input.path.length + 40) := by
  let raw : Spec RationalMarkedInput :=
    { pre := fun input args => ((markedPrefixSpec w).withCost
        fun input _ => 80 * input.2.1.length + 40).pre input.integerInput args
      post := fun input args kept => (markedPrefixSpec w).post input.integerInput args kept }
  have hraw : Meets w markedPrefixProgram 0 raw := by
    obtain ⟨body, hb, ht⟩ := markedPrefixProgram_correct w
    exact ⟨body, hb, fun input args => ht input.integerInput args⟩
  refine hraw.conseq ?_ ?_
  · intro input args
    change (rationalMarkedPrefixSpec w).pre input args * $ (80 * input.path.length + 40 : Nat) ≤
      (markedPrefixSpec w).pre input.integerInput args * $ (80 * input.path.length + 40 : Nat) * Assn.gc
    refine le_trans (Assn.mul_le_mul_of_le ?_ le_rfl) (Assn.le_mul_gc _)
    intro heap credits hpre
    simp only [rationalMarkedPrefixSpec, Assn.iSup_apply, mul_assoc, Assn.pure_mul_apply] at hpre
    obtain ⟨p, source, ⟨hargs, hsource, hwidth⟩, hmem⟩ := hpre
    have hfit := (rationalMarkedCost_fits input.prices input.threshold input.path input.valid).trans_le
      (Nat.pow_le_pow_right (by decide) hwidth)
    have hwidth16 : 16 ≤ w := by unfold markedPrefixWordSize at hwidth; omega
    have hcap16 : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwidth16
    have hcap : 2 < 2 ^ w := by norm_num at hcap16; omega
    have hvalid : ∀ v ∈ input.path, v < (scaledList input.prices).length := by
      simpa only [scaledList_length] using input.valid
    simp only [markedPrefixSpec, RationalMarkedInput.integerInput, Assn.iSup_apply, mul_assoc, Assn.pure_mul_apply]
    exact ⟨p, source, ⟨hargs, hvalid, hfit, hsource, hcap⟩, hmem⟩
  · intro input args kept
    refine le_trans ?_ (Assn.le_mul_gc ((rationalMarkedPrefixSpec w).post input args kept))
    intro heap credits hpost
    simp only [raw, markedPrefixSpec, RationalMarkedInput.integerInput, Assn.iSup_apply,
      mul_assoc, Assn.pure_mul_apply] at hpost
    obtain ⟨p, source, ⟨hargs, he⟩, hmem⟩ := hpost
    have hlen : kept ≤ input.path.length := by
      rw [he]
      exact integerThresholdPrefix_length_le _ _ _
    have htake : input.path.take kept = thresholdPrefix
        (fun v => ((input.prices.getD v default).value : ℝ)) (input.threshold.value : ℝ) input.path := by
      rw [he, integerThresholdPrefix_eq_take]
      exact rationalMarkedPrefix_paper input.prices input.threshold input.path input.valid
    simp only [rationalMarkedPrefixSpec, Assn.iSup_apply, mul_assoc, Assn.pure_mul_apply]
    exact ⟨p, source, ⟨hargs, hlen, htake⟩, hmem⟩

theorem thresholdPrefix_map {V W : Type*} (code : V → W) (prices : W → ℝ)
    (target : ℝ) (path : List V) :
    thresholdPrefix prices target (path.map code) =
      (thresholdPrefix (fun v => prices (code v)) target path).map code := by
  induction path generalizing target with
  | nil => rfl
  | cons v path ih =>
    simp only [List.map_cons, thresholdPrefix]
    split_ifs
    · rfl
    · rw [ih, List.map_cons]

/-- Original graph vertices, including the final marked vertex, are preserved
by the literal finite-vertex encoding used for resource arrays. -/
theorem rationalMarkedPrefix_graph {prices : List Fraction} {G : SimpleGraph (Fin prices.length)}
    {s t : Fin prices.length} (path : G.Walk s t) (threshold : Fraction) :
    rationalMarkedPrefix prices threshold (path.support.map Fin.val) =
      (thresholdPrefix (fun v : Fin prices.length => ((prices.getD v.val default).value : ℝ))
        (threshold.value : ℝ) path.support).map Fin.val := by
  rw [rationalMarkedPrefix_paper prices threshold _ (by
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.isLt)]
  exact thresholdPrefix_map Fin.val _ _ _

end BuyAtBulkTight.Execution.ExactRational
