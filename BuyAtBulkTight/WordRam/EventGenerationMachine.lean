import BuyAtBulkTight.WordRam.EventMassProgram
import BuyAtBulkTight.WordRam.RawEventBounds

/-! A closed event-generation program and its application to the actual raw
input codes.  The paper's literal label bound supplies the finite working-word
conditions; no restriction on demand aspect ratios or on `h` in terms of `r`
is used. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def eventDenominatorProgram : Program :=
  ⟨[makeEventDenominator 1 2 3, exponentResidue, shortRank 4, expandEventMass, Std.bitLength]⟩

theorem eventDenominatorProgram_meets (w b : ℕ) :
    Meets w eventDenominatorProgram 0
      ((makeEventDenominatorSpec w b).withCost fun _ _ => 12 * b + 1000) :=
  makeEventDenominator_meets (p := eventDenominatorProgram) (f := 0) (res := 1)
    (rk := 2) (expand := 3) (bl := 4) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

theorem eventDenominatorProgram_meetsO (w b : ℕ) :
    MeetsO w eventDenominatorProgram 0 (makeEventDenominatorSpec w b) (fun _ _ => b + 1) :=
  MeetsO.of_meets (eventDenominatorProgram_meets w b) (by wram_dominated)

theorem eventDenominatorProgram_deterministic : eventDenominatorProgram.IsDeterministic := by
  intro body member
  change body ∈ [makeEventDenominator 1 2 3, exponentResidue, shortRank 4, expandEventMass, Std.bitLength]
    at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide

def rawEventDenominatorSpec (w b : ℕ) (demand : BinaryRatio) (n : ℕ) (s : Fin 5) : Spec Unit where
  pre := fun _ args => (makeEventDenominatorSpec w b).pre (n, demand.code, 6 ^ s.val) args
  post := fun _ args v =>
    ⌜args = [n, demand.code, 6 ^ s.val] ∧ v = eventDenominator demand.rounded n s⌝

theorem eventDenominatorProgram_raw_meets (w b : ℕ) (demand : BinaryRatio) (n : ℕ) (s : Fin 5) :
    Meets w eventDenominatorProgram 0
      ((rawEventDenominatorSpec w b demand n s).withCost fun _ _ => 12 * b + 1000) := by
  obtain ⟨body, placed, correct⟩ := eventDenominatorProgram_meets w b
  refine ⟨body, placed, ?_⟩
  intro _ args
  have value : eventDenominatorCode n demand.code (6 ^ s.val) = eventDenominator demand.rounded n s := by
    rw [demand.code_eq]
    exact eventDenominatorCode_eq demand.rounded demand.rounded_bits n s
  simpa only [Spec.withCost, rawEventDenominatorSpec, makeEventDenominatorSpec, value] using
    correct (n, demand.code, 6 ^ s.val) args

theorem eventDenominatorProgram_raw_meetsO (w b : ℕ) (demand : BinaryRatio) (n : ℕ) (s : Fin 5) :
    MeetsO w eventDenominatorProgram 0 (rawEventDenominatorSpec w b demand n s) (fun _ _ => b + 1) :=
  MeetsO.of_meets (eventDenominatorProgram_raw_meets w b demand n s) (by wram_dominated)

/-- All nontrivial arithmetic preconditions, including the stored input word,
follow from the actual raw encoding and the paper's integer-label bound. -/
theorem rawEvent_machine_parameters (demand : BinaryRatio) (positive : 0 < demand.value)
    (inputBits r h n : ℕ) (inputSize : demand.bitCount ≤ inputBits) (numerator : 0 < n)
    (label : n ≤ paperLabelBound r h) (s : Fin 5) :
    let b := 3 * wordLength inputBits (r * h) + 17
    let w := paperEventWordBits inputBits r h
    n < 2 ^ b ∧ 0 < demand.code % 2 ^ 18 ∧ 0 < 6 ^ s.val ∧ (6 : ℕ) ^ s.val < 2 ^ 11 ∧
      2 ^ (100 + 2 * b) < 2 ^ w ∧ demand.code < 2 ^ w ∧
      eventDenominator demand.rounded n s < 2 ^ w := by
  dsimp only
  have nbound := label.trans_lt (paperLabelBound_lt inputBits r h)
  have dpos := demand.rounded_pos positive
  have mbound := Nat.size_le.mp demand.rounded_bits
  have mantissa : 0 < demand.rounded.mantissa := by
    by_contra zero
    have equal : demand.rounded.mantissa = 0 := by omega
    simp [Dyadic.value, equal] at dpos
  have low : demand.code % 2 ^ 18 = demand.rounded.mantissa := by
    rw [demand.code_eq]
    unfold Dyadic.encode18
    omega
  have word : demand.code < 2 ^ paperEventWordBits inputBits r h := by
    have codeBound := Nat.size_le.mp (demand.code_bits inputBits (r * h) inputSize)
    apply codeBound.trans_le
    apply Nat.pow_le_pow_right (by decide)
    unfold paperEventWordBits
    omega
  have denominatorBound := eventDenominator_le demand.rounded demand.rounded_bits dpos n numerator s
  have denominatorWord : eventDenominator demand.rounded n s < 2 ^ paperEventWordBits inputBits r h := by
    have scaled := Nat.mul_lt_mul_of_pos_right nbound (Nat.two_pow_pos 42)
    rw [← pow_add] at scaled
    apply (denominatorBound.trans_lt scaled).trans_le
    apply Nat.pow_le_pow_right (by decide)
    unfold paperEventWordBits
    omega
  refine ⟨nbound, by rwa [low], by positivity, offset_lt s, ?_, word, denominatorWord⟩
  apply Nat.pow_lt_pow_right (by decide)
  unfold paperEventWordBits
  omega

#print axioms eventDenominatorProgram_raw_meets
#print axioms eventDenominatorProgram_deterministic
#print axioms rawEvent_machine_parameters

end BuyAtBulkTight.WordRam
