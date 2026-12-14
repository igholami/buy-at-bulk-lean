import BuyAtBulkTight.Tariff.RationalMaxProgram
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.TapeBits

/-! Finite canonical input tapes for the maximum scan. All array/header
premises of the complete machine contract are derived here from the actual
serialized rational values and used-entry flags. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM

def inputHeader (h : ℕ) (j : Fin 32) : ℕ :=
  if j.val = 10 then h else if j.val = 11 then 2
  else if j.val = 12 then 32 else if j.val = 14 then 1 else 0

def addressWords {h : ℕ} (used : Fin h → Bool) : List ℕ :=
  List.ofFn (inputHeader h) ++ List.ofFn (fun i => if used i then 1 else 0)

def scalarWords {h : ℕ} (z : Fin h → ℚ) : List ℚ := [0,0] ++ List.ofFn z

def inputMemory {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) : Memory ℚ :=
  (start (addressWords used) (scalarWords z)).memory

def inputBits {h : ℕ} (z : Fin h → ℚ) : ℕ := 3+totalBits (scalarWords z)

theorem header_word {h : ℕ} (used : Fin h → Bool) (j : Fin 32) :
    (addressWords used)[j.val]? = some (inputHeader h j) := by
  unfold addressWords
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem flag_word {h : ℕ} (used : Fin h → Bool) (j : Fin h) :
    (addressWords used)[32+j.val]? = some (if used j then 1 else 0) := by
  unfold addressWords
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem value_word {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (scalarWords z)[2+j.val]? = some (z j) := by
  unfold scalarWords
  rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [show ([0,0] : List ℚ).length = 2 from rfl, Nat.add_sub_cancel_left,
    List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem memory_header {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) (j : Fin 32) :
    (inputMemory z used).index j = inputHeader h j := by
  change ((addressWords used)[j.val]?).getD 0 = _
  rw [header_word]
  rfl

theorem memory_flag {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) (j : Fin h) :
    (inputMemory z used).index (32+j.val) = if used j then 1 else 0 := by
  change ((addressWords used)[32+j.val]?).getD 0 = _
  rw [flag_word]
  rfl

theorem memory_value {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) (j : Fin h) :
    (inputMemory z used).data (2+j.val) = z j := by
  change ((scalarWords z)[2+j.val]?).getD 0 = _
  rw [value_word]
  rfl

theorem memory_safe {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) :
    Bounded (inputBits z) (inputMemory z used) := by
  intro j
  change ratBits (((scalarWords z)[j]?).getD 0) ≤ 3+totalBits (scalarWords z)
  cases value : (scalarWords z)[j]? with
  | none => simp only [Option.getD_none, show ratBits (0 : ℚ) = 3 by decide]; omega
  | some q =>
    simp only [Option.getD_some]
    have bits := member_bits_le_totalBits (List.mem_of_getElem? value)
    omega

theorem address_word_bound {h : ℕ} (used : Fin h → Bool) (a : ℕ)
    (member : a ∈ addressWords used) : a ≤ h+32 := by
  rcases List.mem_append.mp member with header | flag
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp header
    unfold inputHeader
    split_ifs <;> omega
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp flag
    split_ifs <;> omega

theorem memory_indices {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) (j : ℕ) :
    (inputMemory z used).index j ≤ h+32 := by
  change ((addressWords used)[j]?).getD 0 ≤ _
  cases value : (addressWords used)[j]? with
  | none => exact Nat.zero_le _
  | some a => exact address_word_bound used a (List.mem_of_getElem? value)

theorem inputTable {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) :
    ScanTable z used (inputBits z) 2 32 (inputMemory z used) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, memory_value z used,
    memory_flag z used, memory_safe z used, by unfold inputBits; omega⟩
  · simpa [inputHeader] using memory_header z used 10
  · simpa [inputHeader] using memory_header z used 14
  · simpa [inputHeader] using memory_header z used 11
  · simpa [inputHeader] using memory_header z used 12

def run {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) : Option (State ℚ) :=
  compute (inputMemory z used)

theorem run_correct {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) :
    ∃ final, run z used = some final ∧ final.output = some 0 ∧
      final.index 6 = bestCode (selected z used h) ∧
      final.data 0 = bestValue z (selected z used h) := compute_correct (inputTable z used)

theorem canonical_trace {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (start (addressWords used) (scalarWords z)) steps trace ∧
      steps ≤ 16*h+7 ∧ (trace (Fin.last steps)).output = some 0 ∧
      (trace (Fin.last steps)).index 6 = bestCode (selected z used h) ∧
      (trace (Fin.last steps)).data 0 = bestValue z (selected z used h) ∧
      (∀ i j, ratBits ((trace i).data j) ≤ inputBits z) ∧
      (∀ i j, (trace i).index j ≤ RationalRAM.programBound program+17*h+39) := by
  obtain ⟨steps, trace, execution, cost, halt, code, value, _, _, safe⟩ :=
    program_correct (inputTable z used)
  have initial : RationalRAM.IndexBound (max (RationalRAM.programBound program) (h+32))
      ((inputMemory z used).atPC 0) := by
    intro j
    exact (memory_indices z used j).trans (Nat.le_max_right _ _)
  have index := RationalRAM.trace_index execution initial (Nat.le_max_left _ _)
  refine ⟨steps, trace, execution, cost, halt, code, value, safe, ?_⟩
  intro i j
  have maximum : max (RationalRAM.programBound program) (h+32) ≤
      RationalRAM.programBound program+h+32 := by omega
  exact (index i j).trans (by have := i.isLt; omega)

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.canonical_trace
#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.run_correct
