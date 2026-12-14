import BuyAtBulkTight.WordRam.DyadicOrderKey
import BuyAtBulkTight.External.WordRAM.Std.Bits

/-! Actual constant-time construction of an exact order key from a short
mantissa and signed exponent code.  The only variable shift is at most
thirty-six positions; arbitrary input exponents are added to the bias. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

theorem signedDecode_natAbs (code : ℕ) : (signedDecode code).natAbs = code / 2 := by
  unfold signedDecode
  split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

def dyadicRankCode (bias mantissa code : ℕ) : ℕ :=
  (if code % 2 = 0 then bias + code / 2 else bias - code / 2) + mantissa.size

def dyadicKeyCode (bias mantissa code : ℕ) : ℕ :=
  if mantissa = 0 then 0 else
    dyadicRankCode bias mantissa code * 2 ^ 36 + mantissa * 2 ^ (36 - mantissa.size)

theorem dyadicRankCode_eq (bias mantissa code : ℕ) (bounded : code / 2 ≤ bias) :
    dyadicRankCode bias mantissa code = (Dyadic.mk mantissa (signedDecode code)).orderRank bias := by
  unfold dyadicRankCode Dyadic.orderRank signedDecode
  split_ifs <;> dsimp only <;> omega

theorem dyadicKeyCode_eq (bias mantissa code : ℕ) (bounded : code / 2 ≤ bias) :
    dyadicKeyCode bias mantissa code = (Dyadic.mk mantissa (signedDecode code)).orderKey 36 bias := by
  simp only [dyadicKeyCode, Dyadic.orderKey, Dyadic.normalizedMantissa, dyadicRankCode_eq bias mantissa code bounded]

wram_def makeDyadicKey (bits : ℕ) (mantissa, code, bias) {
  if mantissa == 0 { return 0 }
  size := bits(mantissa)
  magnitude := code / 2
  rank := bias + magnitude
  if code % 2 {
    rank := bias - magnitude
  }
  rank := rank + size
  normalized := mantissa <<< (36 - size)
  return (rank <<< 36) + normalized
}

def makeDyadicKeySpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (mantissa, code, bias) args =>
    ⌜args = [mantissa, code, bias] ∧ mantissa < 2 ^ 36 ∧ code / 2 ≤ bias ∧
      (2 * bias + 37) * 2 ^ 36 < 2 ^ w⌝
  post := fun (mantissa, code, bias) args value =>
    ⌜args = [mantissa, code, bias] ∧ value = dyadicKeyCode bias mantissa code⌝

theorem makeDyadicKey_meets {w : ℕ} {program : Program} {entry bits : ℕ}
    (placed : program.procs[entry]? = some (makeDyadicKey bits))
    (bitsPlaced : program.procs[bits]? = some Std.bitLength) :
    Meets w program entry ((makeDyadicKeySpec w).withCost fun _ _ => 1000) := by
  have bitCorrect := Std.bitLength_meets (w := w) bitsPlaced
  sep_enter ⟨mantissa, code, bias⟩
  have mantissaBound : mantissa < 2 ^ 36 := by assumption
  have exponentBound : code / 2 ≤ bias := by assumption
  have budget : (2 * bias + 37) * 2 ^ 36 < 2 ^ w := by assumption
  have baseBound : 2 ^ 36 < 2 ^ w := by omega
  have smallBound : 36 < 2 ^ w := by omega
  have sizeBound := Nat.size_le.mpr mantissaBound
  have additionBound : bias + code / 2 < 2 ^ w := by omega
  by_cases zero : mantissa = 0
  · subst mantissa
    sep_run
  · have positive := Nat.pos_of_ne_zero zero
    have normalizedBound : mantissa * 2 ^ (36 - mantissa.size) < 2 ^ 36 :=
      (Dyadic.normalizedMantissa_bounds 36 ⟨mantissa, signedDecode code⟩ positive sizeBound).2
    have rankBound : dyadicRankCode bias mantissa code ≤ 2 * bias + 36 := by
      unfold dyadicRankCode
      split_ifs <;> omega
    have codeBound : dyadicKeyCode bias mantissa code < 2 ^ w := by
      rw [dyadicKeyCode_eq bias mantissa code exponentBound]
      exact (Dyadic.orderKey_lt 36 bias ⟨mantissa, signedDecode code⟩
        (by simpa only [signedDecode_natAbs] using exponentBound) sizeBound).trans budget
    simp only [dyadicKeyCode, zero, ite_false] at codeBound
    sep_run
    all_goals simp only [Nat.shiftLeft_eq] at *
    all_goals first
      | omega
      | (simp_all only [dyadicKeyCode, dyadicRankCode, ite_false, ite_true] <;> omega)

def dyadicKeyProgram : Program := ⟨[makeDyadicKey 1, Std.bitLength]⟩

theorem dyadicKeyProgram_meets (w : ℕ) :
    Meets w dyadicKeyProgram 0 ((makeDyadicKeySpec w).withCost fun _ _ => 1000) :=
  makeDyadicKey_meets (by rfl) (by rfl)

theorem dyadicKeyProgram_deterministic : dyadicKeyProgram.IsDeterministic := by
  simp [dyadicKeyProgram, Program.IsDeterministic, makeDyadicKey, Std.bitLength, Stmt.NoRand]

#print axioms dyadicKeyProgram_meets
#print axioms dyadicKeyProgram_deterministic

end BuyAtBulkTight.WordRam
