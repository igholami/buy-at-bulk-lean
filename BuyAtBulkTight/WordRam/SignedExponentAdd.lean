import BuyAtBulkTight.WordRam.DyadicKeyProgram

/-! Addition of encoded arbitrary signed exponents.  The implementation
uses their short magnitude words and never expands a power of two. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def addSignedCodes (first second : ℕ) : ℕ :=
  if first % 2 = second % 2 then 2 * (first / 2 + second / 2) + first % 2
  else if first / 2 < second / 2 then 2 * (second / 2 - first / 2) + second % 2
  else 2 * (first / 2 - second / 2) + first % 2

theorem addSignedCodes_decode (first second : ℕ) :
    signedDecode (addSignedCodes first second) = signedDecode first + signedDecode second := by
  unfold addSignedCodes signedDecode
  split_ifs <;> omega

theorem addSignedCodes_half_le (first second : ℕ) :
    addSignedCodes first second / 2 ≤ first / 2 + second / 2 := by
  unfold addSignedCodes
  split_ifs <;> omega

theorem addSignedCodes_le (first second : ℕ) :
    addSignedCodes first second ≤ 2 * (first / 2 + second / 2) + 1 := by
  unfold addSignedCodes
  split_ifs <;> omega

wram_def addExponentCodes (first, second) {
  firstMagnitude := first / 2
  secondMagnitude := second / 2
  firstSign := first % 2
  secondSign := second % 2
  if firstSign == secondSign {
    return 2 * (firstMagnitude + secondMagnitude) + firstSign
  }
  if firstMagnitude < secondMagnitude {
    return 2 * (secondMagnitude - firstMagnitude) + secondSign
  }
  return 2 * (firstMagnitude - secondMagnitude) + firstSign
}

def addExponentCodesSpec (w bound : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (first, second) args =>
    ⌜args = [first, second] ∧ first / 2 + second / 2 ≤ bound ∧ 2 * bound + 2 < 2 ^ w⌝
  post := fun (first, second) args value =>
    ⌜args = [first, second] ∧ value = addSignedCodes first second⌝

theorem addExponentCodes_meets {w bound : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some addExponentCodes) :
    Meets w program entry ((addExponentCodesSpec w bound).withCost fun _ _ => 100) := by
  sep_enter ⟨first, second⟩
  have exponentBound : first / 2 + second / 2 ≤ bound := by assumption
  have budget : 2 * bound + 2 < 2 ^ w := by assumption
  have firstParity : first % 2 < 2 := Nat.mod_lt _ (by decide)
  have secondParity : second % 2 < 2 := Nat.mod_lt _ (by decide)
  sep_run
  all_goals first
    | omega
    | (simp_all only [addSignedCodes, ite_false, ite_true] <;> (try split_ifs) <;> omega)

def exponentAddProgram : Program := ⟨[addExponentCodes]⟩

theorem exponentAddProgram_meets (w bound : ℕ) :
    Meets w exponentAddProgram 0 ((addExponentCodesSpec w bound).withCost fun _ _ => 100) :=
  addExponentCodes_meets (by rfl)

theorem exponentAddProgram_deterministic : exponentAddProgram.IsDeterministic := by
  simp [exponentAddProgram, Program.IsDeterministic, addExponentCodes, Stmt.NoRand]

#print axioms addSignedCodes_decode
#print axioms exponentAddProgram_meets

end BuyAtBulkTight.WordRam
