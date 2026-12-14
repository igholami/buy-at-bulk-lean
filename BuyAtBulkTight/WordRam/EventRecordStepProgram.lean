import BuyAtBulkTight.WordRam.EventMassProgram
import BuyAtBulkTight.WordRam.RequestEventConstruction

/-! A single positive-label event update.  This procedure computes its bounded
denominator, writes the three actual record fields, and returns the updated
minimum.  Its caller therefore needs only a loop invariant over record prefixes. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def writePositiveEvent (generator : ℕ) (n, code, offset, index, current, pn, pq, pd) {
  denominator := generator(n, code, offset)
  mem[pn] := 4398046511104 * n
  mem[pq] := denominator
  if index == 4 {
    drop := (denominator / 81) * 431
  } else {
    drop := denominator * 5
  }
  mem[pd] := drop
  if current < denominator {
    return current
  } else {
    return denominator
  }
}

def writePositiveEventSpec (w b : ℕ) :
    Spec (Dyadic × ℕ × Fin 5 × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (d, n, s, current, oldn, oldq, oldd) args => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [n, d.encode18, 6 ^ s.val, s.val, current, pn, pq, pd] ∧
      d.mantissa.size ≤ 18 ∧ 0 < d.value ∧ 0 < n ∧ n < 2 ^ b ∧
      current < 2 ^ w ∧ 2 ^ (100 + 2 * b) < 2 ^ w⌝ *
      (pn ↦ oldn) * (pq ↦ oldq) * (pd ↦ oldd)
  post := fun (d, n, s, current, _, _, _) args value => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [n, d.encode18, 6 ^ s.val, s.val, current, pn, pq, pd] ∧
      value = min current (eventDenominator d n s)⌝ *
      (pn ↦ 2 ^ 42 * n) * (pq ↦ eventDenominator d n s) * (pd ↦ directDecrement d n s)

theorem writePositiveEvent_meets {w b : ℕ} {p : Program} {f generator : ℕ}
    (placed : p.procs[f]? = some (writePositiveEvent generator))
    (generatorCorrect : Meets w p generator
      ((makeEventDenominatorSpec w b).withCost fun _ _ => 12 * b + 1000)) :
    Meets w p f ((writePositiveEventSpec w b).withCost fun _ _ => 12 * b + 1080) := by
  sep_enter ⟨d, n, s, current, oldn, oldq, oldd⟩
  have bits : d.mantissa.size ≤ 18 := by assumption
  have positive : 0 < d.value := by assumption
  have npos : 0 < n := by assumption
  have numerator : n < 2 ^ b := by assumption
  have width : 2 ^ (100 + 2 * b) < 2 ^ w := by assumption
  have bounds := requestEventWorking_bound n b w numerator width
  have largeWord : 8192 < 2 ^ w := bounds.1
  have workingBound : (2 ^ 42 * n) * 431 < 2 ^ w := by
    simpa only [Nat.mul_comm n (2 ^ 42)] using bounds.2
  clear bounds
  have numeratorBound : 2 ^ 42 * n < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ (by decide : 0 < 431)).trans_lt workingBound
  have scaleWord : 2 ^ 42 < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ npos).trans_lt numeratorBound
  have denominatorLe : eventDenominator d n s ≤ 2 ^ 42 * n := by
    simpa only [Nat.mul_comm n (2 ^ 42)] using eventDenominator_le d bits positive n npos s
  have denominatorBound : eventDenominator d n s * 431 < 2 ^ w :=
    (Nat.mul_le_mul_right 431 denominatorLe).trans_lt workingBound
  have lastDrop : eventDenominator d n s / 81 * 431 < 2 ^ w :=
    (Nat.mul_le_mul_right 431 (Nat.div_le_self _ _)).trans_lt denominatorBound
  have otherDrop : eventDenominator d n s * 5 < 2 ^ w :=
    (Nat.mul_le_mul_left _ (by decide : 5 ≤ 431)).trans_lt denominatorBound
  have mantissaBound := Nat.size_le.mp bits
  have mantissaPositive : 0 < d.mantissa := by
    by_contra contrary
    have equal : d.mantissa = 0 := by omega
    simp [Dyadic.value, equal] at positive
  have low : 0 < d.encode18 % 2 ^ 18 := by unfold Dyadic.encode18; omega
  have offsetBound := offset_lt s
  have offsetPositive : 0 < (6 : ℕ) ^ s.val := by positivity
  have value := eventDenominatorCode_eq d bits n s
  have dropEq : directDecrement d n s =
      if s.val = 4 then eventDenominator d n s / 81 * 431 else eventDenominator d n s * 5 := rfl
  sep_step from (n, d.encode18, 6 ^ s.val)
  clear low mantissaBound mantissaPositive generatorCorrect
  by_cases last : s.val = 4 <;> simp only [last, ite_true, ite_false] at dropEq <;> sep_run
  all_goals simpa only [hdenominator, value] using lastDrop

theorem writePositiveEvent_noRand (generator : ℕ) : (writePositiveEvent generator).NoRand := by
  simp [writePositiveEvent, Stmt.NoRand]

theorem writePositiveEvent_table_meets {w b : ℕ} {p : Program} {f : ℕ}
    (correct : Meets w p f ((writePositiveEventSpec w b).withCost fun _ _ => 12 * b + 1080))
    (d : Dyadic) (n : ℕ) (bits : d.mantissa.size ≤ 18) (positive : 0 < d.value)
    (npos : 0 < n) (numerator : n < 2 ^ b) (width : 2 ^ (100 + 2 * b) < 2 ^ w) :
    Meets w p f ((eventTableStepSpec w n d.encode18 (eventDenominator d n) (directDecrement d n)).withCost
      fun _ _ => 12 * b + 1080) := by
  obtain ⟨body, placed, triples⟩ := correct
  refine ⟨body, placed, ?_⟩
  rintro ⟨s, current, oldn, oldq, oldd⟩ args
  have original := triples (d, n, s, current, oldn, oldq, oldd) args
  apply original.mono_pre
  intro registers
  dsimp only [Spec.withCost, eventTableStepSpec, writePositiveEventSpec]
  sep_entail

#print axioms writePositiveEvent_meets
#print axioms writePositiveEvent_noRand
#print axioms writePositiveEvent_table_meets

end BuyAtBulkTight.WordRam
