import BuyAtBulkTight.Tariff.RationalSortProgram
import BuyAtBulkTight.Tariff.RationalMaxCanonical

/-! Complete sorting from finite rational input tapes. The caller supplies
only the input values. All headers, initially empty flags, and disjoint
output locations are constructed here. The returned array contains the
paper's sorted throughput values, followed by the exact zero sentinel. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM

def sortInputHeader (h : ℕ) (j : Fin 32) : ℕ :=
  if j.val = 13 then 2+h else inputHeader h j

def sortAddressWords (h : ℕ) : List ℕ :=
  List.ofFn (sortInputHeader h) ++ List.ofFn (fun _ : Fin h => 0)

def sortMemory {h : ℕ} (z : Fin h → ℚ) : Memory ℚ :=
  (start (sortAddressWords h) (scalarWords z)).memory

theorem sort_header_word (h : ℕ) (j : Fin 32) :
    (sortAddressWords h)[j.val]? = some (sortInputHeader h j) := by
  unfold sortAddressWords
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem sort_flag_word {h : ℕ} (j : Fin h) :
    (sortAddressWords h)[32+j.val]? = some 0 := by
  unfold sortAddressWords
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem sortMemory_header {h : ℕ} (z : Fin h → ℚ) (j : Fin 32) :
    (sortMemory z).index j = sortInputHeader h j := by
  change ((sortAddressWords h)[j.val]?).getD 0 = _
  rw [sort_header_word]
  rfl

theorem sortMemory_flag {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (sortMemory z).index (32+j.val) = 0 := by
  change ((sortAddressWords h)[32+j.val]?).getD 0 = _
  rw [sort_flag_word]
  rfl

theorem sortMemory_value {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (sortMemory z).data (2+j.val) = z j := by
  change ((scalarWords z)[2+j.val]?).getD 0 = _
  rw [value_word]
  rfl

theorem sortMemory_zero {h : ℕ} (z : Fin h → ℚ) (j : ℕ) (outside : 2+h ≤ j) :
    (sortMemory z).data j = 0 := by
  change ((scalarWords z)[j]?).getD 0 = 0
  rw [List.getElem?_eq_none (by simpa only [scalarWords, List.length_append,
    List.length_cons, List.length_nil, List.length_ofFn] using outside)]
  rfl

theorem sortMemory_safe {h : ℕ} (z : Fin h → ℚ) :
    Bounded (inputBits z) (sortMemory z) := by
  intro j
  change ratBits (((scalarWords z)[j]?).getD 0) ≤ 3+totalBits (scalarWords z)
  cases value : (scalarWords z)[j]? with
  | none => simp only [Option.getD_none, show ratBits (0 : ℚ) = 3 by decide]; omega
  | some q =>
    simp only [Option.getD_some]
    have bits := member_bits_le_totalBits (List.mem_of_getElem? value)
    omega

theorem sort_address_word_bound (h a : ℕ) (member : a ∈ sortAddressWords h) :
    a ≤ h+32 := by
  rcases List.mem_append.mp member with header | flag
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp header
    unfold sortInputHeader inputHeader
    split_ifs <;> omega
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp flag
    exact Nat.zero_le _

theorem sortMemory_indices {h : ℕ} (z : Fin h → ℚ) (j : ℕ) :
    (sortMemory z).index j ≤ h+32 := by
  change ((sortAddressWords h)[j]?).getD 0 ≤ _
  cases value : (sortAddressWords h)[j]? with
  | none => exact Nat.zero_le _
  | some a => exact sort_address_word_bound h a (List.mem_of_getElem? value)

theorem sortInputTable {h : ℕ} (z : Fin h → ℚ) :
    SortTable z (inputBits z) 2 32 (2+h) (sortMemory z) := by
  refine ⟨by decide, by decide, le_rfl, ?_, ?_, ?_, ?_, ?_,
    sortMemory_value z, sortMemory_flag z, sortMemory_safe z, by unfold inputBits; omega⟩
  · simpa [sortInputHeader, inputHeader] using sortMemory_header z 10
  · simpa [sortInputHeader, inputHeader] using sortMemory_header z 14
  · simpa [sortInputHeader, inputHeader] using sortMemory_header z 11
  · simpa [sortInputHeader, inputHeader] using sortMemory_header z 12
  · simpa [sortInputHeader, inputHeader] using sortMemory_header z 13

def sortRun {h : ℕ} (z : Fin h → ℚ) : Option (State ℚ) := sortCompute (sortMemory z)

theorem sortRun_correct {h : ℕ} (z : Fin h → ℚ) :
    ∃ final, sortRun z = some final ∧ final.output = some 0 ∧
      (∀ j : Fin h, final.data (2+h+j.val) = rationalAt z j.val) ∧
      final.data (2+h+h) = 0 ∧
      (∀ j : Fin h, final.data (2+j.val) = z j) ∧
      Bounded (inputBits z) final.memory := by
  obtain ⟨final, run, halt, values, frame, safe⟩ := sortCompute_correct (sortInputTable z)
  refine ⟨final, run, halt, values, ?_, ?_, safe⟩
  · exact (frame _ (by omega) (Or.inr le_rfl)).trans (sortMemory_zero z _ (by omega))
  · intro j
    exact (frame _ (by omega) (Or.inl (by have := j.isLt; omega))).trans (sortMemory_value z j)

theorem sortBudget_quadratic (h : ℕ) : sortBudget h ≤ 24*(h+1)^2 := by
  unfold sortBudget
  nlinarith

theorem sort_canonical_trace {h : ℕ} (z : Fin h → ℚ) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace sortProgram (start (sortAddressWords h) (scalarWords z)) steps trace ∧
      steps ≤ 24*(h+1)^2 ∧ (trace (Fin.last steps)).output = some 0 ∧
      (∀ j : Fin h, (trace (Fin.last steps)).data (2+h+j.val) = rationalAt z j.val) ∧
      (trace (Fin.last steps)).data (2+h+h) = 0 ∧
      (∀ j : Fin h, (trace (Fin.last steps)).data (2+j.val) = z j) ∧
      (∀ i j, ratBits ((trace i).data j) ≤ inputBits z) ∧
      (∀ i j, (trace i).index j ≤ RationalRAM.programBound sortProgram+h+32+sortBudget h) := by
  obtain ⟨steps, trace, execution, cost, halt, values, frame, safe⟩ :=
    sortProgram_correct (sortInputTable z)
  have initial : RationalRAM.IndexBound (max (RationalRAM.programBound sortProgram) (h+32))
      ((sortMemory z).atPC 0) := by
    intro j
    exact (sortMemory_indices z j).trans (Nat.le_max_right _ _)
  have indices := RationalRAM.trace_index execution initial (Nat.le_max_left _ _)
  refine ⟨steps, trace, execution, cost.trans (sortBudget_quadratic h), halt, values,
    ?_, ?_, safe, ?_⟩
  · exact (frame _ (by omega) (Or.inr le_rfl)).trans (sortMemory_zero z _ (by omega))
  · intro j
    exact (frame _ (by omega) (Or.inl (by have := j.isLt; omega))).trans (sortMemory_value z j)
  · intro i j
    have maximum : max (RationalRAM.programBound sortProgram) (h+32) ≤
        RationalRAM.programBound sortProgram+h+32 := by omega
    exact (indices i j).trans (by have := i.isLt; omega)

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.sortRun_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.sort_canonical_trace
