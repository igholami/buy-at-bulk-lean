import BuyAtBulkTight.WordRam.EventMassConstruction
import BuyAtBulkTight.External.WordRAM.Std.Bits

/-! An actual bounded word-RAM computation of one periodic event denominator.
The input is the integer path numerator, the stored eighteen-bit dyadic code,
and one of the five fixed offsets.  The demand exponent is reduced modulo
thirteen before any shift is evaluated. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def eventDenominatorCode (n code offset : ℕ) : ℕ :=
  let m := code % 2 ^ 18
  let denominator := m * offset
  denominator * 2 ^ eventMassShift (quotientRank29 n denominator)
    (signedResidue13 (code / 2 ^ 18))

theorem eventDenominatorCode_eq (d : Dyadic) (bits : d.mantissa.size ≤ 18) (n : ℕ) (s : Fin 5) :
    eventDenominatorCode n d.encode18 (6 ^ s.val) = eventDenominator d n s := by
  have mantissa := Nat.size_le.mp bits
  have low : d.encode18 % 2 ^ 18 = d.mantissa := by unfold Dyadic.encode18; omega
  have high : d.encode18 / 2 ^ 18 = signedCode d.exponent := by unfold Dyadic.encode18; omega
  simp only [eventDenominatorCode, low, high, eventDenominator, eventMantissa]

wram_def exponentResidue (code) {
  residue := (code / 2) % 13
  if code % 2 {
    return (13 - residue) % 13
  } else {
    return residue
  }
}

def exponentResidueSpec (w : ℕ) : Spec ℕ where
  pre := fun code args => ⌜args = [code] ∧ 13 < 2 ^ w⌝
  post := fun code args v => ⌜args = [code] ∧ v = signedResidue13 code⌝

theorem exponentResidue_meets {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some exponentResidue) :
    Meets w p f ((exponentResidueSpec w).withCost fun _ _ => 50) := by
  sep_enter code
  sep_run
  all_goals simp_all only [signedResidue13, ite_true, ite_false]

private theorem event_working_powers (w b : ℕ) (width : 2 ^ (100 + 2 * b) < 2 ^ w) :
    b + 100 < 2 ^ w ∧ 2 ^ 29 < 2 ^ w ∧ 2 ^ (b + 29) < 2 ^ w ∧
      2 ^ (b + 42) < 2 ^ w ∧ 2 ^ (b + 71) < 2 ^ w := by
  have powBound (a : ℕ) (bound : a ≤ 100 + 2 * b) : 2 ^ a < 2 ^ w :=
    (Nat.pow_le_pow_right (by decide) bound).trans_lt width
  exact ⟨(show b + 100 < 2 ^ (b + 100) from Nat.lt_two_pow_self).trans (powBound _ (by omega)),
    powBound _ (by omega), powBound _ (by omega), powBound _ (by omega), powBound _ (by omega)⟩

wram_def shortRank (bl : ℕ) (n, denominator) {
  nbits := bl(n)
  dbits := bl(denominator)
  nbase := 1 <<< (nbits - 1)
  dbase := 1 <<< (dbits - 1)
  left := n * dbase
  right := denominator * nbase
  rank := nbits - 1 + 29 - (dbits - 1)
  if left < right {
    return rank - 1
  } else {
    return rank
  }
}

def shortRankSpec (w b : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, denominator) args =>
    ⌜args = [n, denominator] ∧ 0 < n ∧ n < 2 ^ b ∧ 0 < denominator ∧ denominator < 2 ^ 29 ∧
      2 ^ (100 + 2 * b) < 2 ^ w⌝
  post := fun (n, denominator) args v => ⌜args = [n, denominator] ∧ v = quotientRank29 n denominator⌝

theorem shortRank_meets {w b : ℕ} {p : Program} {f bl : ℕ}
    (placed : p.procs[f]? = some (shortRank bl))
    (bitsPlaced : p.procs[bl]? = some Std.bitLength) :
    Meets w p f ((shortRankSpec w b).withCost fun _ _ => 12 * b + 600) := by
  have bitsCorrect := Std.bitLength_meets (w := w) bitsPlaced
  sep_enter ⟨n, denominator⟩
  have numerator : 0 < n := by assumption
  have nbound : n < 2 ^ b := by assumption
  have denominatorBound : denominator < 2 ^ 29 := by assumption
  have width : 2 ^ (100 + 2 * b) < 2 ^ w := by assumption
  have powers := event_working_powers w b width
  have numeratorBits := Nat.size_le.mpr nbound
  have denominatorBits := Nat.size_le.mpr denominatorBound
  have nPower : 2 ^ (n.size - 1) < 2 ^ (b + 29) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have dPower : 2 ^ (denominator.size - 1) < 2 ^ 29 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have leftBound : n * 2 ^ (denominator.size - 1) < 2 ^ (b + 29) := by
    have product := Nat.mul_lt_mul_of_lt_of_le nbound dPower.le (Nat.two_pow_pos 29)
    simpa only [pow_add] using product
  have rightBound : denominator * 2 ^ (n.size - 1) < 2 ^ (b + 29) := by
    have base := Nat.pow_le_pow_right (by decide : 0 < 2) (show n.size - 1 ≤ b by omega)
    have product := Nat.mul_lt_mul_of_lt_of_le denominatorBound base (Nat.two_pow_pos b)
    simpa only [pow_add, mul_comm] using product
  sep_run
  all_goals simp only [Nat.one_shiftLeft] at *
  all_goals first
    | omega
    | (simp_all only [quotientRank29, ite_true] <;>
        first | omega | (split_ifs <;> omega))

wram_def expandEventMass (denominator, rank, residue) {
  shift := rank + 13 - (rank + 36 - residue) % 13
  base := 1 <<< shift
  return denominator * base
}

def expandEventMassSpec (w b : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (denominator, rank, residue) args =>
    ⌜args = [denominator, rank, residue] ∧ denominator < 2 ^ 29 ∧ rank ≤ b + 28 ∧ residue < 13 ∧
      2 ^ (100 + 2 * b) < 2 ^ w⌝
  post := fun (denominator, rank, residue) args v =>
    ⌜args = [denominator, rank, residue] ∧ v = denominator * 2 ^ eventMassShift rank residue⌝

theorem expandEventMass_meets {w b : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some expandEventMass) :
    Meets w p f ((expandEventMassSpec w b).withCost fun _ _ => 100) := by
  sep_enter ⟨denominator, rank, residue⟩
  have denominatorBound : denominator < 2 ^ 29 := by assumption
  have rankBound : rank ≤ b + 28 := by assumption
  have width : 2 ^ (100 + 2 * b) < 2 ^ w := by assumption
  have powers := event_working_powers w b width
  have shiftBound := (eventMassShift_bounds rank residue).2
  have power : 2 ^ eventMassShift rank residue < 2 ^ (b + 42) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have product : denominator * 2 ^ eventMassShift rank residue < 2 ^ (b + 71) := by
    have bound := Nat.mul_lt_mul_of_lt_of_le denominatorBound power.le (Nat.two_pow_pos (b + 42))
    convert bound using 1
    rw [← pow_add]
    congr 1
    omega
  unfold eventMassShift at power product shiftBound
  sep_run
  all_goals simp only [Nat.one_shiftLeft] at *
  all_goals first | omega | (simp_all only [eventMassShift] <;> omega)

wram_def makeEventDenominator (res rk expand : ℕ) (n, code, offset) {
  mantissa := code % 262144
  exponentCode := code / 262144
  residue := res(exponentCode)
  denominator := mantissa * offset
  rank := rk(n, denominator)
  result := expand(denominator, rank, residue)
  return result
}

def makeEventDenominatorSpec (w b : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (n, code, offset) args =>
    ⌜args = [n, code, offset] ∧ 0 < n ∧ n < 2 ^ b ∧
      0 < code % 2 ^ 18 ∧ 0 < offset ∧ offset < 2 ^ 11 ∧
      2 ^ (100 + 2 * b) < 2 ^ w⌝
  post := fun (n, code, offset) args v =>
    ⌜args = [n, code, offset] ∧ v = eventDenominatorCode n code offset⌝

theorem makeEventDenominator_meets {w b : ℕ} {p : Program} {f res rk expand bl : ℕ}
    (placed : p.procs[f]? = some (makeEventDenominator res rk expand))
    (resPlaced : p.procs[res]? = some exponentResidue)
    (rankPlaced : p.procs[rk]? = some (shortRank bl))
    (expandPlaced : p.procs[expand]? = some expandEventMass)
    (bitsPlaced : p.procs[bl]? = some Std.bitLength) :
    Meets w p f ((makeEventDenominatorSpec w b).withCost fun _ _ => 12 * b + 1000) := by
  have residueCorrect := exponentResidue_meets (w := w) resPlaced
  have rankCorrect := shortRank_meets (w := w) (b := b) rankPlaced bitsPlaced
  have expandCorrect := expandEventMass_meets (w := w) (b := b) expandPlaced
  sep_enter ⟨n, code, offset⟩
  have numerator : 0 < n := by assumption
  have nbound : n < 2 ^ b := by assumption
  have mantissaPositive : 0 < code % 2 ^ 18 := by assumption
  have offsetPositive : 0 < offset := by assumption
  have offsetBound : offset < 2 ^ 11 := by assumption
  have width : 2 ^ (100 + 2 * b) < 2 ^ w := by assumption
  have powers := event_working_powers w b width
  have numeratorBits := Nat.size_le.mpr nbound
  have mantissaBound := Nat.mod_lt code (by decide : 0 < 2 ^ 18)
  have denominatorBound : (code % 2 ^ 18) * offset < 2 ^ 29 := by
    have product := Nat.mul_lt_mul_of_lt_of_le mantissaBound offsetBound.le (by decide : 0 < 2 ^ 11)
    norm_num at product ⊢
    exact product
  have denominatorPositive := Nat.mul_pos mantissaPositive offsetPositive
  have rankBound := quotientRank29_le n ((code % 2 ^ 18) * offset) numerator
  have residueBound := signedResidue13_lt (code / 2 ^ 18)
  norm_num at mantissaBound mantissaPositive offsetBound denominatorBound rankBound residueBound
  sep_run
  all_goals first
    | omega
    | (simp_all only [eventDenominatorCode, show (2 : ℕ) ^ 18 = 262144 by decide])

#print axioms shortRank_meets
#print axioms expandEventMass_meets
#print axioms makeEventDenominator_meets

end BuyAtBulkTight.WordRam
