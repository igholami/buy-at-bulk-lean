import BuyAtBulkTight.Tariff.PlacedTransportProgram

/-! A value-independent polynomial bound for the single transport program.
The dimensions, not the numerical values of the rational coefficients, control
its instruction count. Scalar bit sizes are controlled separately by the actual
serialized input tape. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport
open OAI.Optimization.LinearProgramming RAM

def Data.dimensionSize (D : Data) : ℕ := D.origin+D.commodities+D.vertices+D.clones+1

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
  have sum : D.origin+D.commodities+D.vertices+D.clones+1 = D.dimensionSize := rfl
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

end BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport

#print axioms BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport.instructionBound_polynomial
