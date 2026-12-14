import BuyAtBulkTight.Tariff.RationalSortCanonical

/-! Finite input for the complete sorting-to-proportion pipeline. Six
scalar work cells precede the input, so the guarded coordinate arithmetic
can retain the original values and the sorted output in the same memory. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline
open OAI.Optimization.LinearProgramming RAM

def header (h : ℕ) (j : Fin 32) : ℕ :=
  if j.val = 11 then 6 else if j.val = 13 then 6+h else MaxScan.inputHeader h j

def addressWords (h : ℕ) : List ℕ :=
  List.ofFn (header h) ++ List.ofFn (fun _ : Fin h => 0)

def scalarWords {h : ℕ} (z : Fin h → ℚ) : List ℚ := List.replicate 6 0 ++ List.ofFn z
def memory {h : ℕ} (z : Fin h → ℚ) : Memory ℚ := (start (addressWords h) (scalarWords z)).memory
def inputBits {h : ℕ} (z : Fin h → ℚ) : ℕ := 3+totalBits (scalarWords z)

theorem header_word (h : ℕ) (j : Fin 32) :
    (addressWords h)[j.val]? = some (header h j) := by
  unfold addressWords
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem flag_word {h : ℕ} (j : Fin h) : (addressWords h)[32+j.val]? = some 0 := by
  unfold addressWords
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem value_word {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (scalarWords z)[6+j.val]? = some (z j) := by
  unfold scalarWords
  rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
  simp only [List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem memory_header {h : ℕ} (z : Fin h → ℚ) (j : Fin 32) :
    (memory z).index j = header h j := by
  change ((addressWords h)[j.val]?).getD 0 = _
  rw [header_word]
  rfl

theorem memory_flag {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (memory z).index (32+j.val) = 0 := by
  change ((addressWords h)[32+j.val]?).getD 0 = _
  rw [flag_word]
  rfl

theorem memory_value {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (memory z).data (6+j.val) = z j := by
  change ((scalarWords z)[6+j.val]?).getD 0 = _
  rw [value_word]
  rfl

theorem memory_zero {h : ℕ} (z : Fin h → ℚ) (j : ℕ) (outside : 6+h ≤ j) :
    (memory z).data j = 0 := by
  change ((scalarWords z)[j]?).getD 0 = 0
  rw [List.getElem?_eq_none (by simpa only [scalarWords, List.length_append,
    List.length_replicate, List.length_ofFn] using outside)]
  rfl

theorem memory_safe {h : ℕ} (z : Fin h → ℚ) : Bounded (inputBits z) (memory z) := by
  intro j
  change ratBits (((scalarWords z)[j]?).getD 0) ≤ 3+totalBits (scalarWords z)
  cases value : (scalarWords z)[j]? with
  | none => simp only [Option.getD_none, show ratBits (0 : ℚ) = 3 by decide]; omega
  | some q =>
    simp only [Option.getD_some]
    have bits := member_bits_le_totalBits (List.mem_of_getElem? value)
    omega

theorem value_bits {h : ℕ} (z : Fin h → ℚ) (i : Fin h) : ratBits (z i) ≤ inputBits z := by
  have bound := memory_safe z (6+i.val)
  rwa [memory_value] at bound

theorem sorted_bits {h : ℕ} (z : Fin h → ℚ) (j : ℕ) : ratBits (rationalAt z j) ≤ inputBits z := by
  unfold rationalAt
  split_ifs with less
  · exact value_bits z _
  · rw [show ratBits (0 : ℚ) = 3 by decide]
    unfold inputBits
    omega

theorem address_word_bound (h a : ℕ) (member : a ∈ addressWords h) : a ≤ h+32 := by
  rcases List.mem_append.mp member with head | flag
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp head
    unfold header MaxScan.inputHeader
    split_ifs <;> omega
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp flag
    exact Nat.zero_le _

theorem memory_indices {h : ℕ} (z : Fin h → ℚ) (j : ℕ) : (memory z).index j ≤ h+32 := by
  change ((addressWords h)[j]?).getD 0 ≤ _
  cases value : (addressWords h)[j]? with
  | none => exact Nat.zero_le _
  | some a => exact address_word_bound h a (List.mem_of_getElem? value)

theorem sortTable {h : ℕ} (z : Fin h → ℚ) :
    MaxScan.SortTable z (inputBits z) 6 32 (6+h) (memory z) := by
  refine ⟨by decide, by decide, le_rfl, ?_, ?_, ?_, ?_, ?_,
    memory_value z, memory_flag z, memory_safe z, by unfold inputBits; omega⟩
  · simpa [header, MaxScan.inputHeader] using memory_header z 10
  · simpa [header, MaxScan.inputHeader] using memory_header z 14
  · simpa [header, MaxScan.inputHeader] using memory_header z 11
  · simpa [header, MaxScan.inputHeader] using memory_header z 12
  · simpa [header, MaxScan.inputHeader] using memory_header z 13

end BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerPipeline.sortTable
