import BuyAtBulkTight.WordRam.DyadicProduct
import BuyAtBulkTight.WordRam.SignedExponentAdd

/-! Exact resource-order keys from the packed codes actually emitted by
the raw-input rounder.  Demand and length are multiplied exactly; no
rational reduction or second coefficient rounding is performed. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def packedDyadicKey (bias code : ℕ) : ℕ :=
  dyadicKeyCode bias (code % 2 ^ 18) (code / 2 ^ 18)

def packedProductKey (bias first second : ℕ) : ℕ :=
  dyadicKeyCode bias ((first % 2 ^ 18) * (second % 2 ^ 18))
    (addSignedCodes (first / 2 ^ 18) (second / 2 ^ 18))

theorem packedDyadicKey_eq (bias code : ℕ) (bounded : code / 2 ^ 18 / 2 ≤ bias) :
    packedDyadicKey bias code = (Dyadic.decode18 code).orderKey 36 bias :=
  dyadicKeyCode_eq _ _ _ bounded

theorem packedProductKey_eq (bias first second : ℕ)
    (bounded : first / 2 ^ 18 / 2 + second / 2 ^ 18 / 2 ≤ bias) :
    packedProductKey bias first second =
      ((Dyadic.decode18 first).product (Dyadic.decode18 second)).orderKey 36 bias := by
  unfold packedProductKey
  rw [dyadicKeyCode_eq _ _ _ ((addSignedCodes_half_le _ _).trans bounded), addSignedCodes_decode]
  rfl

wram_def makePackedDyadicKey (key : ℕ) (code, bias) {
  mantissa := code % 262144
  exponent := code / 262144
  result := key(mantissa, exponent, bias)
  return result
}

def makePackedDyadicKeySpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (code, bias) args =>
    ⌜args = [code, bias] ∧ code / 2 ^ 18 / 2 ≤ bias ∧
      (2 * bias + 37) * 2 ^ 36 < 2 ^ w⌝
  post := fun (code, bias) args value =>
    ⌜args = [code, bias] ∧ value = packedDyadicKey bias code⌝

theorem makePackedDyadicKey_meets {w : ℕ} {program : Program} {entry key bits : ℕ}
    (placed : program.procs[entry]? = some (makePackedDyadicKey key))
    (keyPlaced : program.procs[key]? = some (makeDyadicKey bits))
    (bitsPlaced : program.procs[bits]? = some Std.bitLength) :
    Meets w program entry ((makePackedDyadicKeySpec w).withCost fun _ _ => 1100) := by
  have keyCorrect := makeDyadicKey_meets (w := w) keyPlaced bitsPlaced
  sep_enter ⟨code, bias⟩
  have remainder := Nat.mod_lt code (by decide : 0 < 2 ^ 18)
  sep_run

wram_def makePackedProductKey (add key : ℕ) (first, second, bias) {
  firstMantissa := first % 262144
  secondMantissa := second % 262144
  firstExponent := first / 262144
  secondExponent := second / 262144
  mantissa := firstMantissa * secondMantissa
  exponent := add(firstExponent, secondExponent)
  result := key(mantissa, exponent, bias)
  return result
}

def makePackedProductKeySpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (first, second, bias) args =>
    ⌜args = [first, second, bias] ∧ first / 2 ^ 18 / 2 + second / 2 ^ 18 / 2 ≤ bias ∧
      (2 * bias + 37) * 2 ^ 36 < 2 ^ w⌝
  post := fun (first, second, bias) args value =>
    ⌜args = [first, second, bias] ∧ value = packedProductKey bias first second⌝

theorem makePackedProductKey_meets {w : ℕ} {program : Program} {entry add key bits : ℕ}
    (placed : program.procs[entry]? = some (makePackedProductKey add key))
    (addPlaced : program.procs[add]? = some addExponentCodes)
    (keyPlaced : program.procs[key]? = some (makeDyadicKey bits))
    (bitsPlaced : program.procs[bits]? = some Std.bitLength) :
    Meets w program entry ((makePackedProductKeySpec w).withCost fun _ _ => 1300) := by
  sep_enter ⟨first, second, bias⟩
  have addCorrect := addExponentCodes_meets (w := w) (bound := bias) addPlaced
  have keyCorrect := makeDyadicKey_meets (w := w) keyPlaced bitsPlaced
  have exponentBound : first / 2 ^ 18 / 2 + second / 2 ^ 18 / 2 ≤ bias := by assumption
  have budget : (2 * bias + 37) * 2 ^ 36 < 2 ^ w := by assumption
  have firstRemainder := Nat.mod_lt first (by decide : 0 < 2 ^ 18)
  have secondRemainder := Nat.mod_lt second (by decide : 0 < 2 ^ 18)
  have productBound : first % 2 ^ 18 * (second % 2 ^ 18) < 2 ^ 36 := by
    have product := Nat.mul_lt_mul_of_lt_of_lt firstRemainder secondRemainder
    simpa only [← pow_add] using product
  have productWords : first % 262144 * (second % 262144) < 2 ^ w := by
    change first % 262144 * (second % 262144) < 68719476736 at productBound
    omega
  have sumExponent := (addSignedCodes_half_le (first / 2 ^ 18) (second / 2 ^ 18)).trans exponentBound
  sep_run
  all_goals first | omega | (simp_all only [packedProductKey]; rfl)

def resourceKeyCode (bias buying length demand : ℕ) : ℕ :=
  max (packedDyadicKey bias buying) (packedProductKey bias demand length)

wram_def makeResourceKey (single product : ℕ) (buying, length, demand, bias) {
  buyingKey := single(buying, bias)
  rentalKey := product(demand, length, bias)
  if buyingKey < rentalKey { return rentalKey }
  return buyingKey
}

def makeResourceKeySpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buying, length, demand, bias) args =>
    ⌜args = [buying, length, demand, bias] ∧ buying / 2 ^ 18 / 2 ≤ bias ∧
      demand / 2 ^ 18 / 2 + length / 2 ^ 18 / 2 ≤ bias ∧
      (2 * bias + 37) * 2 ^ 36 < 2 ^ w⌝
  post := fun (buying, length, demand, bias) args value =>
    ⌜args = [buying, length, demand, bias] ∧ value = resourceKeyCode bias buying length demand⌝

theorem makeResourceKey_meets {w : ℕ} {program : Program}
    {entry single product add key bits : ℕ}
    (placed : program.procs[entry]? = some (makeResourceKey single product))
    (singlePlaced : program.procs[single]? = some (makePackedDyadicKey key))
    (productPlaced : program.procs[product]? = some (makePackedProductKey add key))
    (addPlaced : program.procs[add]? = some addExponentCodes)
    (keyPlaced : program.procs[key]? = some (makeDyadicKey bits))
    (bitsPlaced : program.procs[bits]? = some Std.bitLength) :
    Meets w program entry ((makeResourceKeySpec w).withCost fun _ _ => 2600) := by
  have singleCorrect := makePackedDyadicKey_meets (w := w) singlePlaced keyPlaced bitsPlaced
  have productCorrect := makePackedProductKey_meets (w := w) productPlaced addPlaced keyPlaced bitsPlaced
  sep_enter ⟨buying, length, demand, bias⟩
  sep_run
  all_goals simp_all only [resourceKeyCode, max_def] <;> (try split_ifs) <;> omega

def resourceKeyProgram : Program :=
  ⟨[makeResourceKey 1 2, makePackedDyadicKey 4, makePackedProductKey 3 4,
    addExponentCodes, makeDyadicKey 5, Std.bitLength]⟩

theorem resourceKeyProgram_meets (w : ℕ) :
    Meets w resourceKeyProgram 0 ((makeResourceKeySpec w).withCost fun _ _ => 2600) :=
  makeResourceKey_meets (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

theorem resourceKeyProgram_deterministic : resourceKeyProgram.IsDeterministic := by
  simp [resourceKeyProgram, Program.IsDeterministic, makeResourceKey, makePackedDyadicKey,
    makePackedProductKey, addExponentCodes, makeDyadicKey, Std.bitLength, Stmt.NoRand]

#print axioms packedProductKey_eq
#print axioms resourceKeyProgram_meets

end BuyAtBulkTight.WordRam
