import BuyAtBulkTight.Execution.GeneratedPrefixFamily

/-!
# Actual center occurrences occupy only one path slot per level and side

The selected-center lists contain each active row at most once. Consequently the
private branches indexed by a center and one of that center's retained input paths
inject into `level × side × input-path occurrence`. This counts terminal and path
occurrences, so repeated vertex labels in different requests do not require an
extra disjointness assumption. The result bounds physical prefix data; it does not
assign an execution cost to choosing the chronological centers.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)

def centerSlot (c : ChosenCenter lp ret base J) : Fin J × Bool × Fin h :=
  (c.1, (chosenRow lp ret base J c).2, (chosenRow lp ret base J c).1.val)

theorem levelCenters_nodup (j : Nat) : (levelCenters lp ret base j).Nodup :=
  centers_nodup (activeMarks lp ret base j) lp.opening (ρ / 21)
    (sortedRows lp ret base j) ∅ (sortedRows_nodup lp ret base j)

theorem centerSlot_injective : Function.Injective (centerSlot lp ret base J) := by
  rintro ⟨j, x⟩ ⟨k, y⟩ he
  have hj : j = k := congrArg Prod.fst he
  subst k
  have hrow : chosenRow lp ret base J ⟨j, x⟩ = chosenRow lp ret base J ⟨j, y⟩ := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z => z.2.2) he
    · exact congrArg (fun z => z.2.1) he
  have hxy : x = y := (levelCenters_nodup lp ret base j.val).injective_get hrow
  subst y
  rfl

/-- A terminal occurrence has at most one selected copy at each level. -/
theorem center_occurrences_le (i : Fin h) (side : Bool) :
    Fintype.card {c : ChosenCenter lp ret base J //
      (chosenRow lp ret base J c).1.val = i ∧ (chosenRow lp ret base J c).2 = side} ≤ J := by
  classical
  let f : {c : ChosenCenter lp ret base J //
      (chosenRow lp ret base J c).1.val = i ∧ (chosenRow lp ret base J c).2 = side} → Fin J :=
    fun c => c.val.1
  have hf : Function.Injective f := by
    intro c d hd
    apply Subtype.ext
    apply centerSlot_injective lp ret base J
    apply Prod.ext hd
    apply Prod.ext
    · exact c.property.2.trans d.property.2.symm
    · exact c.property.1.trans d.property.1.symm
  simpa using Fintype.card_le_of_injective f hf

abbrev InputPath := (i : Fin h) × ↥(ret i).paths

abbrev CenterPath := (c : ChosenCenter lp ret base J) ×
  ↥(ret (chosenRow lp ret base J c).1.val).paths

def centerPathSlot (b : CenterPath lp ret base J) : Fin J × Bool × InputPath lp ret :=
  (b.1.1, (chosenRow lp ret base J b.1).2, ⟨(chosenRow lp ret base J b.1).1.val, b.2⟩)

theorem centerPathSlot_injective : Function.Injective (centerPathSlot lp ret base J) := by
  intro b d hd
  have hc : b.1 = d.1 := centerSlot_injective lp ret base J <| by
    apply Prod.ext
    · exact congrArg (fun z : Fin J × Bool × InputPath lp ret => z.1) hd
    apply Prod.ext
    · exact congrArg (fun z : Fin J × Bool × InputPath lp ret => z.2.1) hd
    exact congrArg (fun z : Fin J × Bool × InputPath lp ret => z.2.2.1) hd
  rcases b with ⟨c, p⟩
  rcases d with ⟨d, q⟩
  dsimp only at hc
  subst d
  have hp : p = q := by
    have hpath := congrArg (fun z => z.2.2) hd
    exact Sigma.mk.inj_iff.mp hpath |>.2 |> eq_of_heq
  subst q
  rfl

/-- The weight may be the input-path length, a word count, or one per path.
There is no multiplicative factor for the number of unrelated centers. -/
theorem center_path_weight_le (weight : InputPath lp ret → Nat) :
    (∑ b : CenterPath lp ret base J, weight (centerPathSlot lp ret base J b).2.2) ≤
      2 * J * ∑ p : InputPath lp ret, weight p := by
  classical
  calc
    (∑ b : CenterPath lp ret base J, weight (centerPathSlot lp ret base J b).2.2) ≤
        ∑ s : Fin J × Bool × InputPath lp ret, weight s.2.2 :=
      Finset.sum_le_sum_of_injOn (centerPathSlot lp ret base J)
        (centerPathSlot_injective lp ret base J).injOn (Finset.subset_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    _ = 2 * J * ∑ p : InputPath lp ret, weight p := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_bool, Nat.nsmul_eq_mul]
      ring

def retainedInputSize : Nat :=
  ∑ p : InputPath lp ret, (lp.path p.1 p.2.val).val.support.length

theorem center_prefix_storage_le :
    (∑ b : CenterPath lp ret base J,
      (lp.path (chosenRow lp ret base J b.1).1.val b.2.val).val.support.length) ≤
      2 * J * retainedInputSize lp ret :=
  center_path_weight_le lp ret base J (fun p => (lp.path p.1 p.2.val).val.support.length)

theorem center_prefix_slots_le :
    Fintype.card (CenterPath lp ret base J) ≤ 2 * J * Fintype.card (InputPath lp ret) := by
  simpa using center_path_weight_le lp ret base J (fun _ => 1)

theorem inputPath_count_le_size : Fintype.card (InputPath lp ret) ≤ retainedInputSize lp ret := by
  classical
  calc
    Fintype.card (InputPath lp ret) = ∑ _p : InputPath lp ret, 1 := by simp
    _ ≤ retainedInputSize lp ret := by
      apply Finset.sum_le_sum
      intro p _
      simp only [SimpleGraph.Walk.length_support]
      omega

abbrev OriginalPath := (i : Fin h) × ↥(lp.paths i)

def originalInputSize : Nat :=
  ∑ p : OriginalPath lp, (lp.path p.1 p.2.val).val.support.length

def retainedToOriginal (p : InputPath lp ret) : OriginalPath lp :=
  ⟨p.1, ⟨p.2.val, (Finset.mem_filter.mp p.2.property).1⟩⟩

theorem retainedToOriginal_injective : Function.Injective (retainedToOriginal lp ret) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ he
  have hij : i = j := congrArg Sigma.fst he
  subst j
  have hpq : p = q := by
    apply Subtype.ext
    have heq := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    exact congrArg (fun z : ↥(lp.paths i) => z.val) heq
  subst q
  rfl

theorem retainedInputSize_le_original : retainedInputSize lp ret ≤ originalInputSize lp := by
  classical
  exact Finset.sum_le_sum_of_injOn (retainedToOriginal lp ret)
    (retainedToOriginal_injective lp ret).injOn (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)

theorem center_prefix_storage_le_original :
    (∑ b : CenterPath lp ret base J,
      (lp.path (chosenRow lp ret base J b.1).1.val b.2.val).val.support.length) ≤
      2 * J * originalInputSize lp :=
  (center_prefix_storage_le lp ret base J).trans
    (Nat.mul_le_mul_left _ (retainedInputSize_le_original lp ret))

theorem center_prefix_slots_le_original :
    Fintype.card (CenterPath lp ret base J) ≤ 2 * J * originalInputSize lp :=
  (center_prefix_slots_le lp ret base J).trans <| Nat.mul_le_mul_left _ <|
    (inputPath_count_le_size lp ret).trans (retainedInputSize_le_original lp ret)

theorem center_count_le_prefix_slots :
    Fintype.card (ChosenCenter lp ret base J) ≤ Fintype.card (CenterPath lp ret base J) := by
  classical
  let f : ChosenCenter lp ret base J → CenterPath lp ret base J :=
    fun c => ⟨c, ⟨(ret (chosenRow lp ret base J c).1.val).chosen,
      (ret (chosenRow lp ret base J c).1.val).chosen_mem⟩⟩
  exact Fintype.card_le_of_injective f (fun _ _ he => congrArg Sigma.fst he)

/-- One center copy, one binary fan node per branch, and at most the full retained
path per branch use at most `6 J A` physical nodes over all selected centers. -/
theorem total_private_fan_storage_le_original
    (prefixLength : CenterPath lp ret base J → Nat)
    (hlen : ∀ b, prefixLength b ≤
      (lp.path (chosenRow lp ret base J b.1).1.val b.2.val).val.support.length) :
    Fintype.card (ChosenCenter lp ret base J) + Fintype.card (CenterPath lp ret base J) +
        (∑ b, prefixLength b) ≤ 6 * J * originalInputSize lp := by
  have hbranches := center_prefix_slots_le_original lp ret base J
  have hcenters := (center_count_le_prefix_slots lp ret base J).trans hbranches
  have hlength := (Finset.sum_le_sum (fun b _ => hlen b)).trans
    (center_prefix_storage_le_original lp ret base J)
  nlinarith

end BuyAtBulkTight.Execution.CenterPrefix
