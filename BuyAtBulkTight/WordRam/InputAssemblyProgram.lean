import BuyAtBulkTight.WordRam.InputAssembly
import BuyAtBulkTight.External.WordRAM.Std.Array

/-! Constant-cost exponent packing after the two input scans. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def packedInputCode (numeratorLength denominatorLength quotientCode : ℕ) : ℕ :=
  quotientCode % 2 ^ 18 + 2 ^ 18 * signedDifference
    (numeratorLength - 18 + quotientCode / 2 ^ 18) (denominatorLength - 18 + 36)

wram_def packInputExponent (nlength, dlength, code) {
  mantissa := code % 262144
  positive := nlength - 18 + code / 262144
  negative := dlength - 18 + 36
  if positive < negative {
    signcode := 2 * (negative - positive) + 1
  } else {
    signcode := 2 * (positive - negative)
  }
  return mantissa + 262144 * signcode
}

def packInputExponentSpec (w total : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (nlength, dlength, code) args =>
    ⌜args = [nlength, dlength, code] ∧ nlength + dlength ≤ total ∧
      code < 2 ^ 24 ∧ inputWordBudget total < 2 ^ w⌝
  post := fun (nlength, dlength, code) args v =>
    ⌜args = [nlength, dlength, code] ∧ v = packedInputCode nlength dlength code⌝

theorem packInputExponent_meets {w total : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some packInputExponent) :
    Meets w p f ((packInputExponentSpec w total).withCost fun _ _ => 100) := by
  sep_enter ⟨nlength, dlength, code⟩
  have lengths : nlength + dlength ≤ total := by assumption
  have shortCode : code < 2 ^ 24 := by assumption
  have budget : inputWordBudget total < 2 ^ w := by assumption
  have working := assembly_working_bounds nlength dlength code total lengths shortCode
  norm_num [inputWordBudget] at budget
  norm_num at working
  sep_run
  all_goals try simp only [packedInputCode, signedDifference, show (2 : ℕ) ^ 18 = 262144 by decide]
  all_goals first
    | nlinarith only [budget]
    | (rw [← hpositive, ← hnegative]
       first
       | (simp only [ite_eq_left hcond, hsigncode]; done)
       | simp only [ite_eq_right (Nat.not_lt.mpr hcond), hsigncode])

theorem packInputExponent_meetsO {w total : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some packInputExponent) :
    MeetsO w p f (packInputExponentSpec w total) (fun _ _ => 1) :=
  MeetsO.of_meets (packInputExponent_meets placed) (by wram_dominated)

theorem packInputExponent_noRand : packInputExponent.NoRand := by decide

#print axioms packInputExponent_meets
#print axioms packInputExponent_meetsO

end BuyAtBulkTight.WordRam
