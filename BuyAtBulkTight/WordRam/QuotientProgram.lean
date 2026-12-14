import BuyAtBulkTight.WordRam.QuotientEncoding
import BuyAtBulkTight.External.WordRAM.Std.Bits

/-! The constant-cost bounded quotient on the word RAM. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def quotientRound (bl : ℕ) (n, d) {
  if n {
    scaled := n * 68719476736
    whole := scaled / d
    bits := bl(whole)
    shift := bits - 18
    base := 1 <<< shift
    mantissa := whole / base
    if whole % base + scaled % d {
      mantissa := mantissa + 1
    }
    if mantissa == 262144 {
      mantissa := 131072
      shift := shift + 1
    }
    return mantissa + 262144 * shift
  } else {
    return 0
  }
}

def quotientRoundSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, d) args =>
    ⌜args = [n, d] ∧ 0 < d ∧ n ≤ 2 ^ 18 ∧ d < 2 ^ 18 ∧ 2 ^ 56 < 2 ^ w⌝
  post := fun (n, d) args v => ⌜args = [n, d] ∧ v = quotientWordCode n d⌝

private theorem quotientWordCode_readout (n d whole shift raw : ℕ) (positive : n ≠ 0)
    (whole_eq : whole = n * 68719476736 / d) (shift_eq : shift = whole.size - 18)
    (raw_eq : raw = whole / 2 ^ shift) :
    quotientWordCode n d =
      (if raw + (if whole % 2 ^ shift + n * 68719476736 % d = 0 then 0 else 1) = 262144
        then 131072 else raw + (if whole % 2 ^ shift + n * 68719476736 % d = 0 then 0 else 1)) +
      262144 * (shift + if raw + (if whole % 2 ^ shift + n * 68719476736 % d = 0 then 0 else 1) = 262144
        then 1 else 0) := by
  have mantissa_eq : wordMantissa n d = raw +
      if whole % 2 ^ shift + n * 68719476736 % d = 0 then 0 else 1 := by
    change (n * 68719476736 / d) / 2 ^ ((n * 68719476736 / d).size - 18) +
      (if (n * 68719476736 / d) % 2 ^ ((n * 68719476736 / d).size - 18) +
        n * 68719476736 % d = 0 then 0 else 1) = _
    rw [← whole_eq, ← shift_eq, ← raw_eq]
  have shift' : quotientDiscard n d = shift := by
    change (n * 68719476736 / d).size - 18 = shift
    rw [← whole_eq, ← shift_eq]
  simp only [quotientWordCode, ite_eq_right positive, wordOutputMantissa, wordOutputShift,
    mantissa_eq, shift']
  norm_num

theorem quotientRound_meets {w : ℕ} {p : Program} {f bl : ℕ}
    (placed : p.procs[f]? = some (quotientRound bl))
    (bitLengthPlaced : p.procs[bl]? = some Std.bitLength) :
    Meets w p f ((quotientRoundSpec w).withCost fun _ _ => 1000) := by
  have bitLengthCorrect := Std.bitLength_meets (w := w) bitLengthPlaced
  sep_enter ⟨n, d⟩
  have denominator : 0 < d := by assumption
  have numeratorBits : n ≤ 2 ^ 18 := by assumption
  have denominatorBits : d < 2 ^ 18 := by assumption
  have width : 2 ^ 56 < 2 ^ w := by assumption
  by_cases zero : n = 0
  · subst n
    sep_run
  · have positive := Nat.pos_of_ne_zero zero
    have size := quotientFloor_size n d positive denominator numeratorBits denominatorBits
    have discard := quotientDiscard_bounds n d positive denominator numeratorBits denominatorBits
    have base := Nat.pow_le_pow_right (by decide : 0 < 2) discard.2
    have mantissa := leadingDown_lt 18 (quotientFloor n d)
    have remainder := Nat.mod_lt (quotientFloor n d) (Nat.two_pow_pos (quotientDiscard n d))
    have inputRemainder := Nat.mod_lt (quotientScaled n) denominator
    have inputBound : quotientScaled n ≤ 2 ^ 54 := by
      unfold quotientScaled
      norm_num at numeratorBits ⊢
      omega
    have floorBound := Nat.div_le_self (quotientScaled n) d
    dsimp [leadingDown, discardedBits, quotientDiscard, quotientFloor, quotientScaled] at size discard base mantissa remainder inputRemainder inputBound floorBound
    norm_num at size discard base mantissa remainder inputRemainder inputBound floorBound
    norm_num at width
    sep_run
    all_goals simp only [Nat.one_shiftLeft] at *
    all_goals
      have wordSize : whole.size ≤ 55 := by rw [hwhole]; exact size.2
      have shiftBound : shift ≤ 37 := by omega
      have rawBound : mantissa_1 < 262144 := by rw [hmantissa_1, hshift, hwhole]; exact mantissa
      have lowRemainder := Nat.mod_lt whole (Nat.two_pow_pos shift)
      have powerBound := Nat.pow_le_pow_right (by decide : 0 < 2) shiftBound
      norm_num at powerBound denominatorBits
      first
      | (rw [quotientWordCode_readout n d whole shift mantissa_1 zero hwhole hshift hmantissa_1]
         simp only [hcond_1, hcond_2, ite_true, ite_false, add_zero])
      | (nlinarith only [lowRemainder, powerBound, inputRemainder, width, denominatorBits,
          rawBound, shiftBound])

theorem quotientRound_meetsO {w : ℕ} {p : Program} {f bl : ℕ}
    (placed : p.procs[f]? = some (quotientRound bl))
    (bitLengthPlaced : p.procs[bl]? = some Std.bitLength) :
    MeetsO w p f (quotientRoundSpec w) (fun _ _ => 1) :=
  MeetsO.of_meets (quotientRound_meets placed bitLengthPlaced) (by wram_dominated)

theorem quotientRound_noRand (bl : ℕ) : (quotientRound bl).NoRand := by
  simp [quotientRound, Stmt.NoRand]

#print axioms quotientRound_meets
#print axioms quotientRound_meetsO
#print axioms quotientRound_noRand

end BuyAtBulkTight.WordRam
