import BuyAtBulkTight.Tariff.CloneCanonicalInput

/-! A value-independent polynomial bound for the single transport program.
The dimensions, not the numerical values of the rational coefficients, control
its instruction count. Scalar bit sizes are controlled separately by the actual
serialized input tape. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.CloneTransport
open OAI.Optimization.LinearProgramming RAM

def Data.dimensionSize (D : Data) : ℕ := D.commodities+D.vertices+D.clones+1

theorem Data.dimension_bounds (D : Data) :
    1 ≤ D.dimensionSize ∧ D.commodities ≤ D.dimensionSize ∧
      D.vertices ≤ D.dimensionSize ∧ D.clones ≤ D.dimensionSize := by
  unfold Data.dimensionSize
  omega

theorem Data.entries_polynomial (D : Data) : D.entries ≤ D.dimensionSize^3 := by
  obtain ⟨_, h, _, c⟩ := D.dimension_bounds
  calc
    D.entries ≤ D.dimensionSize*D.dimensionSize*D.dimensionSize :=
      Nat.mul_le_mul (Nat.mul_le_mul h c) c
    _ = D.dimensionSize^3 := by ring

theorem Data.address_polynomial (D : Data) : D.addressBound+1 ≤ 72*D.dimensionSize^3 := by
  obtain ⟨positive, h, n, c⟩ := D.dimension_bounds
  have one : 1 ≤ D.dimensionSize^3 := one_le_pow₀ positive
  have linear : D.dimensionSize ≤ D.dimensionSize^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < D.dimensionSize)
      (by decide : 1 ≤ 3)
  have square : D.commodities*D.clones ≤ D.dimensionSize^3 := by
    calc
      D.commodities*D.clones ≤ D.dimensionSize^2 := by
        simpa only [pow_two] using Nat.mul_le_mul h c
      _ ≤ D.dimensionSize^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have cube : D.commodities*D.vertices*D.vertices ≤ D.dimensionSize^3 := by
    calc
      D.commodities*D.vertices*D.vertices ≤
          D.dimensionSize*D.dimensionSize*D.dimensionSize :=
        Nat.mul_le_mul (Nat.mul_le_mul h n) n
      _ = D.dimensionSize^3 := by ring
  have entries := D.entries_polynomial
  have sum : D.commodities+D.vertices+D.clones+1 = D.dimensionSize := rfl
  dsimp only [Data.addressBound, Data.outputStart, Data.flowStart]
  omega

theorem instructionBound_polynomial (D : Data) :
    instructionBound D ≤ 100000000*D.dimensionSize^12 := by
  have positive := D.dimension_bounds.1
  have one : 1 ≤ D.dimensionSize^12 := one_le_pow₀ positive
  have small : D.dimensionSize^3 ≤ D.dimensionSize^12 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  calc
    instructionBound D ≤ D.dimensionSize^3*(200*(72*D.dimensionSize^3)^3+15)+8 := by
      unfold instructionBound CloneAddresses.instructionBound
      exact Nat.add_le_add_right
        (Nat.mul_le_mul D.entries_polynomial
          (Nat.add_le_add_right (Nat.mul_le_mul_left 200
            (Nat.pow_le_pow_left D.address_polynomial 3)) 15)) 8
    _ = 74649600*D.dimensionSize^12+15*D.dimensionSize^3+8 := by ring
    _ ≤ 100000000*D.dimensionSize^12 := by omega

/-- Complete finite-input execution statement: one fixed program, actual
instruction trace, explicit strongly polynomial operation bound, and polynomial
scalar/address sizes throughout the computation. -/
theorem polynomial_canonical_trace (D : Data) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (start D.addressWords D.scalarWords) steps trace ∧
      steps ≤ 100000000*D.dimensionSize^12 ∧
      (trace (Fin.last steps)).output = some 0 ∧
      (∀ i : Fin D.commodities, ∀ a b : Fin D.clones,
        (trace (Fin.last steps)).data (D.outputAddress i a b) = D.value i a b) ∧
      (∀ i j, ratBits ((trace i).data j) ≤ 3+10*D.inputBits) ∧
      (∀ i j, (trace i).index j ≤
        RationalRAM.programBound program + 72*D.dimensionSize^3 +
          100000000*D.dimensionSize^12) := by
  obtain ⟨steps, trace, run, cost, halt, values, safe, indices⟩ := canonical_trace D
  refine ⟨steps, trace, run, cost.trans (instructionBound_polynomial D),
    halt, values, safe, ?_⟩
  intro i j
  have count := instructionBound_polynomial D
  have addresses := D.address_polynomial
  have maximum : max (RationalRAM.programBound program) D.addressBound ≤
      RationalRAM.programBound program + D.addressBound := by omega
  exact (indices i j).trans (by omega)

end BuyAtBulkTight.Tariff.RationalMachine.CloneTransport

#print axioms BuyAtBulkTight.Tariff.RationalMachine.CloneTransport.polynomial_canonical_trace
