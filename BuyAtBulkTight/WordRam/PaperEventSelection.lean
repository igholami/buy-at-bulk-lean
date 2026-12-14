import BuyAtBulkTight.WordRam.EventSelectionProgram
import BuyAtBulkTight.WordRam.RawSortedSweep

/-! The paper's literal label and word bounds discharge the complete event
selection program's arithmetic hypotheses.  Its output fraction satisfies the
weighted finite averaging bound for the same demands and integer labels. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep
open scoped BigOperators

theorem paperEventSelection_preconditions (inputBits r h : ℕ) (resources : 0 < r)
    (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (labels : ∀ i, n i ≤ paperLabelBound r h) :
    let b := 3 * wordLength inputBits (r * h) + 17
    let B := paperLabelBound r h
    let C := generatedEventCap B
    let T := generatedEventTotalBound h B
    let maximum := generatedEventKeyMaximum B
    let W := paperEventWordBits inputBits r h
    (∀ i, (d i).mantissa.size ≤ 18 ∧ 0 < (d i).value ∧ n i < 2 ^ b) ∧
      2 ^ (100 + 2 * b) < 2 ^ W ∧ 5 * h + 1 < 2 ^ W ∧ 2 < 2 ^ W ∧
      1 ≤ C ∧ C ^ 2 < 2 ^ W ∧ C ^ 3 < 2 ^ W ∧ C * T * C < 2 ^ W ∧ T < 2 ^ W ∧
      periodicBaseMass d n + eventDropSum (periodicEvents d n) ≤ T ∧
      (∀ event ∈ periodicEvents d n,
        event.numerator ≤ C ∧ 0 < event.denominator ∧ event.denominator ≤ C) ∧
      (∀ key ∈ eventKeys C (periodicEvents d n), key ≤ maximum) ∧
      (maximum + 1) * (5 * h + 1) < 2 ^ W := by
  dsimp only
  obtain ⟨length, two, cap, square, cube, product, total, events, keys, packed⟩ :=
    paperSortedSweep_preconditions inputBits r h resources d n bits positive labels
  rw [periodicEvents_length] at length packed
  have width : 2 ^ (100 + 2 * (3 * wordLength inputBits (r * h) + 17)) <
      2 ^ paperEventWordBits inputBits r h := by
    apply Nat.pow_lt_pow_right (by decide)
    unfold paperEventWordBits
    omega
  have totalWord : generatedEventTotalBound h (paperLabelBound r h) <
      2 ^ paperEventWordBits inputBits r h :=
    (paperGeneratedEventTotal_lt inputBits r h resources).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold paperEventWordBits; omega))
  exact ⟨fun i => ⟨bits i, positive i, (labels i).trans_lt (paperLabelBound_lt inputBits r h)⟩,
    width, length, two, cap, square, cube, product, totalWord, total, events, keys, packed⟩

theorem paperEventSelection_cost (inputBits r h : ℕ) (resources : 0 < r) :
    eventSelectionCost (3 * wordLength inputBits (r * h) + 17) h ≤
      40000 * (h + 1) * (wordLength inputBits (r * h) + 1) := by
  have sorted := paperSortedSweep_cost inputBits r h resources
  unfold eventSelectionCost eventRecordArrayCost
  nlinarith only [sorted, Nat.zero_le h, Nat.zero_le (wordLength inputBits (r * h))]

def paperEventSelectionSpec (inputBits r h : ℕ) (d : Fin h → Dyadic) (n : Fin h → ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × EventSortBuffers × List ℕ) where
  pre := fun (oldn, oldq, oldd, buffer, old) args =>
    ⨆ (codes : ℕ) (numerators : ℕ) (pn : ℕ) (pq : ℕ) (pd : ℕ) (pk : ℕ) (pi : ℕ) (pt : ℕ)
      (on : ℕ) (oq : ℕ) (od : ℕ) (output : ℕ),
    ⌜args = [codes, numerators, h, generatedEventCap (paperLabelBound r h),
      pn, pq, pd, pk, pi, pt, on, oq, od, output] ∧
      oldn.length = 5 * h ∧ oldq.length = 5 * h ∧ oldd.length = 5 * h ∧
      buffer.Sized (5 * h) ∧ old.length = 3⌝ *
      Assn.list codes (List.ofFn fun i => (d i).encode18) * Assn.list numerators (List.ofFn n) *
      Assn.list pn oldn * Assn.list pq oldq * Assn.list pd oldd *
      Assn.list pk buffer.keys * Assn.list pi buffer.index * Assn.list pt buffer.temporary *
      Assn.list on buffer.numerators * Assn.list oq buffer.denominators * Assn.list od buffer.decrements *
      Assn.list output old
  post := fun (oldn, oldq, oldd, buffer, old) args value =>
    (generateAndSweepSpec (paperEventWordBits inputBits r h)
      (3 * wordLength inputBits (r * h) + 17) h (generatedEventCap (paperLabelBound r h))
      (generatedEventKeyMaximum (paperLabelBound r h)) (generatedEventTotalBound h (paperLabelBound r h))).post
      (d, n, oldn, oldq, oldd, buffer, old) args value *
    ⌜(let shift := sortedPeriodicShift d n (generatedEventCap (paperLabelBound r h));
      1 ≤ shift ∧ shift < 8192 ∧
        (∑ i, (d i).value * periodicRound ((n i : ℚ) / (d i).value) shift) ≤
          (45 / 16 : ℚ) * ∑ i, (n i : ℚ))⌝

theorem eventSelectionProgram_paper_meets (inputBits r h : ℕ) (resources : 0 < r)
    (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (labels : ∀ i, n i ≤ paperLabelBound r h) :
    Meets (paperEventWordBits inputBits r h) eventSelectionProgram 0
      ((paperEventSelectionSpec inputBits r h d n).withCost fun _ _ =>
        eventSelectionCost (3 * wordLength inputBits (r * h) + 17) h) := by
  obtain ⟨entries, width, length, two, cap, square, cube, product, totalWord, total, events, keys, packed⟩ :=
    paperEventSelection_preconditions inputBits r h resources d n bits positive labels
  have good := sortedPeriodicShift_good d n bits positive (generatedEventCap (paperLabelBound r h))
    (fun i => by
      apply max_le
      · exact Nat.le_add_right 1 _
      · exact (Nat.mul_le_mul_right (2 ^ 42) (labels i)).trans (Nat.le_add_left _ _))
  obtain ⟨goodLower, goodUpper, goodCost⟩ := good
  obtain ⟨body, placed, triples⟩ := eventSelectionProgram_meets (paperEventWordBits inputBits r h)
    (3 * wordLength inputBits (r * h) + 17) h (generatedEventCap (paperLabelBound r h))
    (generatedEventKeyMaximum (paperLabelBound r h)) (generatedEventTotalBound h (paperLabelBound r h))
  refine ⟨body, placed, ?_⟩
  rintro ⟨oldn, oldq, oldd, buffer, old⟩ args
  have original := triples (d, n, oldn, oldq, oldd, buffer, old) args
  refine (original.mono_pre (fun registers => ?_)).mono_post (fun outcome registers => ?_)
  · dsimp only [Spec.withCost, paperEventSelectionSpec, generateAndSweepSpec]
    sep_entail
  · dsimp only [Spec.withCost, paperEventSelectionSpec]
    sep_entail

#print axioms paperEventSelection_preconditions
#print axioms eventSelectionProgram_paper_meets

end BuyAtBulkTight.WordRam
