import BuyAtBulkTight.WordRam.PaperEventSelection

/-! Instantiate event production and selection with the actual once-rounded
input demands and the deletion-derived integer path numerators.  The demand
words are exactly those returned by the raw input scanner. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM
open BuyAtBulk
open scoped BigOperators

theorem rawSelectedDemand_codes (I : Instance) (data : RawInstanceInput I) :
    (List.ofFn fun i => (data.demand i).code) =
      List.ofFn (fun i => (rawSelectedDemands I data i).encode18) := by
  congr 1
  funext i
  exact (data.demand i).code_eq

theorem rawEventSelection_inputWords (I : Instance) (data : RawInstanceInput I)
    (inputBits : ℕ) (input : ∀ i, (data.demand i).bitCount ≤ inputBits) :
    ∀ code ∈ (List.ofFn fun i => (data.demand i).code),
      code < 2 ^ paperEventWordBits inputBits I.resourceCount I.requestCount := by
  intro code member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  have encoded := Nat.size_le.mp
    ((data.demand i).code_bits inputBits (I.resourceCount * I.requestCount) (input i))
  exact encoded.trans_le (Nat.pow_le_pow_right (by decide) (by unfold paperEventWordBits; omega))

/-- Two input arrays, three generated-event arrays, six sort buffers, and the
three-word result fit at consecutive addresses.  This uses `h < 2^w` directly. -/
theorem paperEventSelection_storage (inputBits r h : ℕ) (resources : 0 < r) :
    47 * h + 3 < 2 ^ paperEventWordBits inputBits r h := by
  have requests := requestCount_lt_word inputBits r h resources
  have small : 47 * h + 3 < 2 ^ (wordLength inputBits (r * h) + 6) := by
    rw [pow_add]
    norm_num
    omega
  exact small.trans_le (Nat.pow_le_pow_right (by decide) (by unfold paperEventWordBits; omega))

theorem eventSelectionProgram_raw_meets (I : Instance) (data : RawInstanceInput I)
    (inputBits : ℕ) (resources : 0 < I.resourceCount) (Z : ℚ) (positive : 0 < Z)
    (selected : Fin I.requestCount → Fin I.pathCount)
    (retained : ∀ i a, a ∈ I.uses (selected i) →
      (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤
        ((4 * I.resourceCount * I.requestCount : ℕ) : ℚ) * Z) :
    Meets (paperEventWordBits inputBits I.resourceCount I.requestCount) eventSelectionProgram 0
      ((paperEventSelectionSpec inputBits I.resourceCount I.requestCount
        (rawSelectedDemands I data)
        (rawSelectedNumerators I data (2 * I.resourceCount * I.requestCount * 10000) Z selected)).withCost
        fun _ _ => eventSelectionCost
          (3 * wordLength inputBits (I.resourceCount * I.requestCount) + 17) I.requestCount) := by
  apply eventSelectionProgram_paper_meets inputBits I.resourceCount I.requestCount resources
    (rawSelectedDemands I data)
    (rawSelectedNumerators I data (2 * I.resourceCount * I.requestCount * 10000) Z selected)
    (fun i => (data.demand i).rounded_bits) (rawSelectedDemand_pos I data)
  exact rawSelectedNumerator_le I data (4 * I.resourceCount * I.requestCount)
    (2 * I.resourceCount * I.requestCount * 10000) Z positive selected retained

/-- The fraction written by the program has this objective bound on the same
rounded input and path labels; no second coefficient rounding occurs. -/
theorem eventSelectionProgram_raw_objective (I : Instance) (data : RawInstanceInput I)
    (Z : ℚ) (positive : 0 < Z) (selected : Fin I.requestCount → Fin I.pathCount)
    (retained : ∀ i a, a ∈ I.uses (selected i) →
      (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤
        ((4 * I.resourceCount * I.requestCount : ℕ) : ℚ) * Z) :
    let Q := 2 * I.resourceCount * I.requestCount * 10000
    let shift := sortedPeriodicShift (rawSelectedDemands I data)
      (rawSelectedNumerators I data Q Z selected)
      (generatedEventCap (paperLabelBound I.resourceCount I.requestCount))
    1 ≤ shift ∧ shift < 8192 ∧
      (∑ i, (roundRawInstance I data).demand i *
        periodicRound (RawLabels.pathLabel I data Q Z i (selected i)) shift) ≤
        (45 / 16 : ℚ) * ∑ i, (RawLabels.pathNumerator I data Q Z i (selected i) : ℚ) :=
  rawSortedShift_good I data (4 * I.resourceCount * I.requestCount)
    (2 * I.resourceCount * I.requestCount * 10000) Z positive selected retained

#print axioms eventSelectionProgram_raw_meets
#print axioms eventSelectionProgram_raw_objective

end BuyAtBulkTight.WordRam
