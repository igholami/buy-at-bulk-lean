import BuyAtBulkTight.Tariff.CloneCoordinateAddresses

/-! Compute one compact clone transport coordinate from the original
transport array, proportion array, and clone-parent map. The finite program
includes the address calculation, all three loads, both multiplications,
and the destination store. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.CloneCoordinate
open OAI.Optimization.LinearProgramming
open RAM RAM.Block CloneAddresses

def block : Block := .seq CloneAddresses.block tripleProduct

def value (m : Memory ℚ) : ℚ :=
  m.data (sourceLeft m) * m.data (sourceRight m) * m.data (sourceFlow m)

structure Input (B A : ℕ) (m : Memory ℚ) : Prop where
  safe : Bounded (3+10*B) m
  map_low : 64 ≤ m.index 11
  input_bound : ∀ i : Fin 20, m.index i ≤ A
  left_bound : parentLeft m ≤ A
  right_bound : parentRight m ≤ A
  source_left_range : 3 ≤ sourceLeft m ∧ sourceLeft m ≤ A
  source_right_range : 3 ≤ sourceRight m ∧ sourceRight m ≤ A
  source_flow_range : 3 ≤ sourceFlow m ∧ sourceFlow m ≤ A
  destination_range : 3 ≤ destination m ∧ destination m ≤ A
  left_bits : ratBits (m.data (sourceLeft m)) ≤ B
  right_bits : ratBits (m.data (sourceRight m)) ≤ B
  flow_bits : ratBits (m.data (sourceFlow m)) ≤ B

theorem block_correct (m : Memory ℚ) (B A : ℕ) (input : Input B A m) :
    ∃ cost t, Eval (Bounded (3+10*B)) block m cost t ∧
      cost ≤ CloneAddresses.instructionBound A + 6 ∧
      t.data (destination m) = value m ∧
      (∀ j, 3 ≤ j → j ≠ destination m → t.data j = m.data j) ∧
      (∀ i : Fin 20, t.index i ≤ A) ∧
      (∀ j, 6 ≤ j → j < 20 → t.index j = m.index j) ∧
      (∀ j, 64 ≤ j → t.index j = m.index j) := by
  obtain ⟨k, u, addresses, bound, data, left, right, flow, dest, parentA, parentB, params, map⟩ :=
    CloneAddresses.block_correct m (3+10*B) A input.safe input.map_low
      input.input_bound input.left_bound input.right_bound
  have source_low (i : ℕ) (less : i < 3) : 3 ≤ u.index i := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · rw [left]; exact input.source_left_range.1
    · rw [right]; exact input.source_right_range.1
    · rw [flow]; exact input.source_flow_range.1
  have source_bits (i : ℕ) (less : i < 3) : ratBits (u.data (u.index i)) ≤ B := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rw [data]
    rcases cases with rfl | rfl | rfl
    · rw [left]; exact input.left_bits
    · rw [right]; exact input.right_bits
    · rw [flow]; exact input.flow_bits
  have product := tripleProduct_correct u B addresses.safe_end source_low source_bits
  refine ⟨k+6, tripleResult u, addresses.seq product, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have output := tripleResult_output u
    simpa only [dest, left, right, flow, data, value] using output
  · intro j low different
    have other : j ≠ u.index 3 := by rwa [dest]
    exact (tripleResult_frame u j low other).trans (congrFun data j)
  · intro i
    rw [tripleResult_index]
    by_cases small : i.val < 6
    · have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq
      · rw [eq, left]; exact input.source_left_range.2
      · rw [eq, right]; exact input.source_right_range.2
      · rw [eq, flow]; exact input.source_flow_range.2
      · rw [eq, dest]; exact input.destination_range.2
      · rw [eq, parentA]; exact input.left_bound
      · rw [eq, parentB]; exact input.right_bound
    · rw [params _ (by omega) i.isLt]
      exact input.input_bound i
  · intro j low high
    exact (congrFun (tripleResult_index u) j).trans (params j low high)
  · intro j low
    exact (congrFun (tripleResult_index u) j).trans (map j low)

end BuyAtBulkTight.Tariff.RationalMachine.CloneCoordinate

#print axioms BuyAtBulkTight.Tariff.RationalMachine.CloneCoordinate.block_correct
