import BuyAtBulkTight.Tariff.CloneInputWords
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.TapeBits

/-! The transport program on its actual finite input tapes. The encoding
invariant is proved here, with no memory-layout premise. The scalar-bit
parameter is the total encoded size of the actual input tape. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.CloneTransport
open OAI.Optimization.LinearProgramming
open RAM

def Data.memory (D : Data) : Memory ℚ := (start D.addressWords D.scalarWords).memory
def Data.inputBits (D : Data) : ℕ := totalBits D.scalarWords

theorem Data.memory_header (D : Data) (j : Fin 64) : D.memory.index j = D.header j := by
  change (D.addressWords[j.val]?).getD 0 = _
  rw [D.header_word]
  rfl

theorem Data.memory_parent (D : Data) (a : Fin D.clones) :
    D.memory.index (64+a.val) = (D.parent a).val := by
  change (D.addressWords[64+a.val]?).getD 0 = _
  rw [D.parent_word]
  rfl

theorem Data.memory_proportion (D : Data) (i : Fin D.commodities) (a : Fin D.clones) :
    D.memory.data (D.proportionAddress i a) = D.proportion i a := by
  change (D.scalarWords[D.proportionAddress i a]?).getD 0 = _
  rw [D.proportion_word]
  rfl

theorem Data.memory_flow (D : Data) (i : Fin D.commodities) (a b : Fin D.vertices) :
    D.memory.data (D.flowAddress i a b) = D.flow i a b := by
  change (D.scalarWords[D.flowAddress i a b]?).getD 0 = _
  rw [D.flow_word]
  rfl

theorem Data.memory_indices (D : Data) (j : ℕ) : D.memory.index j ≤ D.addressBound := by
  change (D.addressWords[j]?).getD 0 ≤ _
  cases value : D.addressWords[j]? with
  | none => simp only [Option.getD_none]; exact Nat.zero_le _
  | some a =>
    simp only [Option.getD_some]
    exact D.address_bound a (List.mem_of_getElem? value)

theorem Data.memory_safe (D : Data) : Bounded (3+10*D.inputBits) D.memory := by
  intro j
  change ratBits ((D.scalarWords[j]?).getD 0) ≤ _
  cases value : D.scalarWords[j]? with
  | none =>
    simp only [Option.getD_none, show ratBits (0 : ℚ) = 3 by decide]
    omega
  | some q =>
    simp only [Option.getD_some]
    exact (member_bits_le_totalBits (List.mem_of_getElem? value)).trans (by
      unfold Data.inputBits
      omega)

theorem Data.encoding (D : Data) : Encoding D D.inputBits D.memory := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, D.memory_parent,
    D.memory_proportion, D.memory_flow, ?_, ?_, D.memory_safe,
    fun j => D.memory_indices j⟩
  · simpa [Data.header] using D.memory_header 9
  · simpa [Data.header] using D.memory_header 10
  · simpa [Data.header] using D.memory_header 11
  · simpa [Data.header] using D.memory_header 12
  · simpa [Data.header] using D.memory_header 13
  · simpa [Data.header] using D.memory_header 14
  · simpa [Data.header] using D.memory_header 15
  · intro i a
    exact member_bits_le_totalBits (List.mem_of_getElem? (D.proportion_word i a))
  · intro i a b
    exact member_bits_le_totalBits (List.mem_of_getElem? (D.flow_word i a b))

/-- Execute the single fixed transport program on its finite canonical input. -/
def run (D : Data) : Option (State ℚ) := compute D D.memory

theorem run_correct (D : Data) :
    ∃ final, run D = some final ∧ final.output = some 0 ∧
      (∀ i : Fin D.commodities, ∀ a b : Fin D.clones,
        final.data (D.outputAddress i a b) = D.value i a b) ∧
      (∀ j, 3 ≤ j → j < D.outputStart → final.data j = D.memory.data j) ∧
      Bounded (3+10*D.inputBits) final.memory :=
  compute_correct D D.inputBits D.memory D.encoding

theorem canonical_trace (D : Data) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (start D.addressWords D.scalarWords) steps trace ∧
      steps ≤ instructionBound D ∧
      (trace (Fin.last steps)).output = some 0 ∧
      (∀ i : Fin D.commodities, ∀ a b : Fin D.clones,
        (trace (Fin.last steps)).data (D.outputAddress i a b) = D.value i a b) ∧
      (∀ i j, ratBits ((trace i).data j) ≤ 3+10*D.inputBits) ∧
      (∀ i j, (trace i).index j ≤
        max (RationalRAM.programBound program) D.addressBound + instructionBound D) := by
  obtain ⟨steps, trace, checked, count, halted, values, _, safe⟩ :=
    program_correct D D.inputBits D.memory D.encoding
  have initial : RationalRAM.IndexBound (max (RationalRAM.programBound program) D.addressBound)
      (D.memory.atPC 0) := by
    intro j
    exact (D.memory_indices j).trans (Nat.le_max_right _ _)
  have all := RationalRAM.trace_index checked initial (Nat.le_max_left _ _)
  refine ⟨steps, trace, checked, count, halted, values, safe, ?_⟩
  intro i j
  exact (all i j).trans (by have := i.isLt; omega)

end BuyAtBulkTight.Tariff.RationalMachine.CloneTransport

#print axioms BuyAtBulkTight.Tariff.RationalMachine.CloneTransport.canonical_trace
#print axioms BuyAtBulkTight.Tariff.RationalMachine.CloneTransport.run_correct
