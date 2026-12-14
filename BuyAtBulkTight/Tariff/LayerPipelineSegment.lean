import BuyAtBulkTight.Tariff.RationalSortProgram
import BuyAtBulkTight.Tariff.LayerArrayHeaders
import BuyAtBulkTight.Tariff.LayerArrayProgram
import BuyAtBulkTight.Tariff.LowIndexFrame

/-! The sorting-to-proportion computation on a selected segment of a larger
memory. Its frame preserves completed vertices, future inputs, and all
future flag segments. These guarantees support an actual graph-wide loop. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerSegment
open OAI.Optimization.LinearProgramming RAM RAM.Block

structure Table {h : ℕ} (z : Fin h → ℚ) (B source flags sorted : ℕ)
    (initial : Memory ℚ) : Prop where
  sort : MaxScan.SortTable z (9+12*B) source flags sorted initial
  source_low : 6 ≤ source
  sentinel : initial.data (sorted+h) = 0
  value_bits : ∀ i, ratBits (z i) ≤ B
  zero_bits : 3 ≤ B

def proportionBase (sorted h : ℕ) : ℕ := sorted+h+1
def block : Block := .seq MaxScan.sortBody (.seq LayerHeaders.block LayerArray.body)
def instructionBound (h : ℕ) : ℕ := MaxScan.sortBudget h+7+4*h+LayerArray.instructionBound h

theorem sorted_bits {h : ℕ} {z : Fin h → ℚ} {B source flags sorted : ℕ}
    {initial : Memory ℚ} (table : Table z B source flags sorted initial) (k : ℕ) :
    ratBits (rationalAt z k) ≤ B := by
  unfold rationalAt
  split_ifs
  · exact table.value_bits _
  · simpa only [show ratBits (0 : ℚ) = 3 by decide] using table.zero_bits

theorem block_correct {h : ℕ} {z : Fin h → ℚ} {B source flags sorted : ℕ}
    {initial : Memory ℚ} (table : Table z B source flags sorted initial) :
    ∃ cost final, Eval (Bounded (9+12*B)) block initial cost final ∧
      cost+1 ≤ instructionBound h ∧
      (∀ i : Fin h, ∀ j : Option (Fin h),
        final.data (proportionBase sorted h+i.val*(h+1)+LayerArray.copyOffset j) =
          RationalCopies.proportion z i j) ∧
      (∀ k, k ≤ h → final.data (sorted+k) = rationalAt z k) ∧
      (∀ j, 6 ≤ j → (j < sorted ∨ sorted+(h+1)^2 ≤ j) → final.data j = initial.data j) ∧
      (∀ j, j < 3 → final.index j = initial.index j) ∧
      (∀ j, 32 ≤ j → (j < flags ∨ flags+h ≤ j) → final.index j = initial.index j) := by
  obtain ⟨sortCost, sortedMemory, sortRun, sortCount, sortInv⟩ := MaxScan.sortBody_correct table.sort
  obtain ⟨values, scalarFrame, _⟩ := sortInv.finished
  obtain ⟨state, _, sortMem⟩ := sortInv
  have size := (sortMem.parameters 10 (by decide) (by decide)).trans table.sort.size
  have sourcePtr := (sortMem.parameters 11 (by decide) (by decide)).trans table.sort.source_header
  have sortedPtr := (sortMem.parameters 13 (by decide) (by decide)).trans table.sort.output_header
  have sorted_low : 6 ≤ sorted := by
    have := table.source_low
    have := table.sort.input_before_output
    omega
  have endpoints (k : ℕ) (within : k ≤ h) : sortedMemory.data (sorted+k) = rationalAt z k := by
    by_cases less : k < h
    · exact values ⟨k,less⟩
    · have equal : k = h := by omega
      subst k
      rw [scalarFrame _ (by omega) (Or.inr le_rfl), table.sentinel]
      simp only [rationalAt, lt_self_iff_false, ↓reduceDIte]
  obtain ⟨headerCost, ready, headerRun, headerCount, data, sourceReady, sizeReady,
    sortedReady, outReady, headerFrame⟩ := LayerHeaders.block_correct sortedMemory (9+12*B) sortRun.safe_end
  have arrayTable : LayerArray.Table z B source sorted (proportionBase sorted h) ready := by
    refine ⟨table.source_low, table.sort.input_before_output, by unfold proportionBase; omega,
      sourceReady.trans sourcePtr, ?_, sizeReady.trans size, sortedReady.trans sortedPtr,
      ?_, ?_, ?_, ?_, headerRun.safe_end⟩
    · simpa only [sortedPtr, size, proportionBase] using outReady
    · intro i
      exact (congrFun data _).trans ((scalarFrame _ (by have := table.source_low; omega)
        (Or.inl (by have := i.isLt; have := table.sort.input_before_output; omega))).trans (table.sort.values i))
    · intro k within
      exact (congrFun data _).trans (endpoints k within)
    · intro i
      rw [data, scalarFrame _ (by have := table.source_low; omega)
        (Or.inl (by have := i.isLt; have := table.sort.input_before_output; omega)), table.sort.values]
      exact table.value_bits i
    · intro k within
      rw [data, endpoints k within]
      exact sorted_bits table k
  obtain ⟨arrayCost, final, arrayRun, arrayCount, inv⟩ := LayerArray.body_correct arrayTable
  have end_eq : proportionBase sorted h+h*(h+1) = sorted+(h+1)^2 := by
    unfold proportionBase
    ring
  refine ⟨sortCost+(headerCost+arrayCost), final, sortRun.seq (headerRun.seq arrayRun),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [size] at headerCount
    unfold instructionBound
    omega
  · intro i j
    exact inv.output i (by simpa only [Nat.sub_zero] using i.isLt) j
  · intro k within
    exact (inv.data_frame _ (by omega) (Or.inl (by unfold proportionBase; omega))).trans
      (arrayTable.sorted_values k within)
  · intro j low outside
    rw [inv.data_frame j low (by rw [end_eq]; unfold proportionBase; omega), data]
    exact scalarFrame j (by omega) (by
      have : sorted+h ≤ sorted+(h+1)^2 := by nlinarith
      omega)
  · intro j low
    exact (arrayRun.low_index_frame (by decide) low).trans
      ((headerRun.low_index_frame (by decide) low).trans (sortMem.low_indices j low))
  · intro j high outside
    exact (inv.index_frame j (by omega)).trans ((headerFrame j high).trans
      (sortMem.high_indices j (by omega) outside))

theorem instructionBound_quadratic (h : ℕ) : instructionBound h ≤ 100*(h+1)^2 := by
  unfold instructionBound MaxScan.sortBudget LayerArray.instructionBound
  nlinarith

end BuyAtBulkTight.Tariff.RationalMachine.LayerSegment

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerSegment.block_correct
