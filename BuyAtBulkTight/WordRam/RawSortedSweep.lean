import BuyAtBulkTight.WordRam.GeneratedEventBounds
import BuyAtBulkTight.WordRam.SortedSweepProgram

/-! The exact arithmetic interface for sorting and scanning the actual
once-rounded input's event records.  The cap and all working-word inequalities
come from the paper's deletion-derived integer-label bound. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk
open scoped BigOperators

theorem paperSortedSweep_preconditions (inputBits r h : ℕ) (resources : 0 < r)
    (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (labels : ∀ i, n i ≤ paperLabelBound r h) :
    let B := paperLabelBound r h
    let C := generatedEventCap B
    let T := generatedEventTotalBound h B
    let maximum := generatedEventKeyMaximum B
    let W := paperEventWordBits inputBits r h
    let events := periodicEvents d n
    events.length + 1 < 2 ^ W ∧ 2 < 2 ^ W ∧ 1 ≤ C ∧
      C ^ 2 < 2 ^ W ∧ C ^ 3 < 2 ^ W ∧ C * T * C < 2 ^ W ∧
      periodicBaseMass d n + eventDropSum events ≤ T ∧
      (∀ event ∈ events, event.numerator ≤ C ∧ 0 < event.denominator ∧ event.denominator ≤ C) ∧
      (∀ key ∈ eventKeys C events, key ≤ maximum) ∧
      (maximum + 1) * (events.length + 1) < 2 ^ W := by
  dsimp only
  obtain ⟨square, cube, packed, length, two, products⟩ := paperGeneratedEvent_parameters inputBits r h resources
  refine ⟨by rw [periodicEvents_length]; exact length, two, by unfold generatedEventCap; omega,
    square, cube, products, generatedEvent_initial_bound d n bits positive _ labels, ?_, ?_, ?_⟩
  · intro event member
    have bounds := generatedEvent_bounds d n bits positive _ labels event member
    exact ⟨bounds.1, bounds.2.1, bounds.2.2.1⟩
  · exact generatedEvent_key_bound d n bits positive _ labels
  · rw [periodicEvents_length]
    exact packed

/-- The sort term retains its actual logarithm of the request count, and is
bounded directly by the input word length.  No `h ≤ poly(r)` step is used. -/
theorem paperSortedSweep_cost (inputBits r h : ℕ) (resources : 0 < r) :
    sortedSweepCost (5 * h) ≤ 20000 * (h + 1) * (wordLength inputBits (r * h) + 1) := by
  have length := paperGeneratedEventLength_lt inputBits r h resources
  have logarithm : Nat.clog 2 (5 * h) ≤ wordLength inputBits (r * h) + 3 :=
    Nat.clog_le_of_le_pow (by omega)
  have product := Nat.mul_le_mul_left (5 * h) logarithm
  unfold sortedSweepCost eventSortCost _root_.WordRAM.Std.msortCost
  nlinarith only [product, Nat.zero_le h, Nat.zero_le (wordLength inputBits (r * h))]

def rawSortedShift (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (Z : ℚ)
    (selected : Fin I.requestCount → Fin I.pathCount) : ℚ :=
  sortedPeriodicShift (rawSelectedDemands I data) (rawSelectedNumerators I data Q Z selected)
    (generatedEventCap (I.resourceCount * (A * Q)))

theorem rawSortedShift_good (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (Z : ℚ)
    (positive : 0 < Z) (selected : Fin I.requestCount → Fin I.pathCount)
    (retained : ∀ i a, a ∈ I.uses (selected i) →
      (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * Z) :
    1 ≤ rawSortedShift I data A Q Z selected ∧ rawSortedShift I data A Q Z selected < 8192 ∧
      (∑ i, (roundRawInstance I data).demand i *
        periodicRound (RawLabels.pathLabel I data Q Z i (selected i)) (rawSortedShift I data A Q Z selected)) ≤
      (45 / 16 : ℚ) * ∑ i, (RawLabels.pathNumerator I data Q Z i (selected i) : ℚ) := by
  have labels := rawSelectedNumerator_le I data A Q Z positive selected retained
  have cap (i : Fin I.requestCount) :
      max 1 (rawSelectedNumerators I data Q Z selected i * 2 ^ 42) ≤
        generatedEventCap (I.resourceCount * (A * Q)) := by
    have scaled := Nat.mul_le_mul_right (2 ^ 42) (labels i)
    unfold generatedEventCap
    omega
  exact sortedPeriodicShift_good (rawSelectedDemands I data) (rawSelectedNumerators I data Q Z selected)
    (fun i => (data.demand i).rounded_bits) (rawSelectedDemand_pos I data) _ cap

#print axioms paperSortedSweep_preconditions
#print axioms paperSortedSweep_cost
#print axioms rawSortedShift_good

end BuyAtBulkTight.WordRam
