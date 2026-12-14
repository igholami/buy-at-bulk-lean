import BuyAtBulkTight.WordRam.DyadicKeyScale
import BuyAtBulkTight.External.WordRAM.Std.Bits

/-! A fixed word-RAM routine constructing the encoded bottleneck scale.
It emits a one-bit mantissa and a signed exponent, without evaluating the
possibly huge or tiny power represented by that exponent. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def makeKeyScale (key, bias) {
  if key == 0 { return 0 }
  rank := key / 68719476736
  if rank < bias + 1 {
    magnitude := bias + 1 - rank
    return 1 + 262144 * (2 * magnitude + 1)
  }
  magnitude := rank - bias - 1
  return 1 + 262144 * (2 * magnitude)
}

def makeKeyScaleSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (key, bias) args =>
    ⌜args = [key, bias] ∧ key < (2 * bias + 37) * 2 ^ 36 ∧
      (2 * bias + 37) * 2 ^ 36 < 2 ^ w⌝
  post := fun (key, bias) args value =>
    ⌜args = [key, bias] ∧ value = keyScaleCode bias key⌝

theorem makeKeyScale_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some makeKeyScale) :
    Meets w program entry ((makeKeyScaleSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨key, bias⟩
  have keyBound : key < (2 * bias + 37) * 2 ^ 36 := by assumption
  have budget : (2 * bias + 37) * 2 ^ 36 < 2 ^ w := by assumption
  have rankBound : key / 68719476736 ≤ 2 * bias + 36 := by omega
  have outputBound := keyScaleCode_lt bias key w keyBound budget
  sep_run
  all_goals first
    | omega
    | (simp_all only [keyScaleCode, keyScaleExponentCode, ite_true, ite_false] <;>
        (try split_ifs) <;> omega)

def dyadicScaleProgram : Program := ⟨[makeKeyScale]⟩

theorem dyadicScaleProgram_meets (w : ℕ) :
    Meets w dyadicScaleProgram 0 ((makeKeyScaleSpec w).withCost fun _ _ => 100) :=
  makeKeyScale_meets (by rfl)

theorem dyadicScaleProgram_deterministic : dyadicScaleProgram.IsDeterministic := by
  simp [dyadicScaleProgram, Program.IsDeterministic, makeKeyScale, Stmt.NoRand]

#print axioms dyadicScaleProgram_meets
#print axioms dyadicScaleProgram_deterministic

end BuyAtBulkTight.WordRam
