import BuyAtBulkTight.Solver.BoundedDyadicCeiling
import BuyAtBulkTight.External.WordRAM.Std.Bits

/-!
# WordRAM execution of the guarded dyadic ceiling

The rejection word is `cap + 1`; every retained output is at most `cap`.
The two procedures implement the positive and negative constructor of the
signed exponent. A bit-length scan is charged explicitly in each procedure.
-/

set_option autoImplicit false
namespace BuyAtBulkTight.Execution.BoundedDyadicMachine
open _root_.WordRAM _root_.WordRAM.Sep
open BuyAtBulkTight.Solver

def readout (cap n : ℕ) (e : ℤ) : ℕ :=
  (BoundedDyadicCeiling.compute cap n e).getD (cap + 1)

theorem readout_pos (cap n e : ℕ) :
    readout cap n (.ofNat e) =
      if n = 0 then 0 else if cap.size ≤ e then cap + 1 else
        if n * 2 ^ e ≤ cap then n * 2 ^ e else cap + 1 := by
  by_cases zero : n = 0
  · simp [readout, BoundedDyadicCeiling.compute, zero]
  by_cases large : cap.size ≤ e
  · simp [readout, BoundedDyadicCeiling.compute, zero, large]
  by_cases within : n * 2 ^ e ≤ cap <;>
    simp [readout, BoundedDyadicCeiling.compute, zero, large, within]

theorem readout_neg (cap n e : ℕ) :
    readout cap n (.negSucc e) =
      if n = 0 then 0 else
        let x := if n.size ≤ e + 1 then 1 else
          Sequential.IntegerUpdates.ceilDiv n (2 ^ (e + 1))
        if x ≤ cap then x else cap + 1 := by
  by_cases zero : n = 0
  · simp [readout, BoundedDyadicCeiling.compute, zero]
  by_cases large : n.size ≤ e + 1
  · by_cases within : 1 ≤ cap <;>
      simp [readout, BoundedDyadicCeiling.compute, zero, large, within]
  · by_cases within : Sequential.IntegerUpdates.ceilDiv n (2 ^ (e + 1)) ≤ cap <;>
      simp [readout, BoundedDyadicCeiling.compute, zero, large, within]

theorem readout_reject_iff (cap n : ℕ) (e : ℤ) :
    readout cap n e = cap + 1 ↔ (cap : ℝ) < BoundedDyadicCeiling.value n e := by
  rw [← BoundedDyadicCeiling.compute_none_iff]
  unfold readout
  cases h : BoundedDyadicCeiling.compute cap n e with
  | none => simp
  | some k =>
    have bound := BoundedDyadicCeiling.output_le h
    simp only [Option.getD_some, reduceCtorEq, iff_false]
    omega

wram_def positiveCeiling (bl : ℕ) (cap, n, exponent) {
  if n {
    bits := bl(cap)
    if exponent < bits {
      base := 1 <<< exponent
      result := n * base
      if cap < result {
        return cap + 1
      } else {
        return result
      }
    } else {
      return cap + 1
    }
  } else {
    return 0
  }
}

wram_def negativeCeiling (bl : ℕ) (cap, n, exponent) {
  if n {
    bits := bl(n)
    shift := exponent + 1
    result := 1
    if shift < bits {
      base := 1 <<< shift
      result := (n + base - 1) / base
    }
    if cap < result {
      return cap + 1
    } else {
      return result
    }
  } else {
    return 0
  }
}

def ceilingSpec (negative : Bool) (w b : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (cap, n, e) args =>
    ⌜args = [cap, n, e] ∧ cap < 2 ^ b ∧ n < 2 ^ b ∧ e + 1 < 2 ^ w ∧
      2 ^ (2 * b + 2) < 2 ^ w⌝
  post := fun (cap, n, e) args v =>
    ⌜args = [cap, n, e] ∧ v = readout cap n (if negative then .negSucc e else .ofNat e)⌝

private theorem word_bounds {w b cap n : ℕ} (hc : cap < 2 ^ b) (hn : n < 2 ^ b)
    (hw : 2 ^ (2 * b + 2) < 2 ^ w) :
    1 < 2 ^ w ∧ 2 ^ b < 2 ^ w ∧ cap + 1 < 2 ^ w ∧
      cap.size ≤ b ∧ n.size ≤ b ∧ b < 2 ^ w := by
  have power : 2 ^ b < 2 ^ (2 * b + 2) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have bp : b < 2 ^ b := Nat.lt_two_pow_self
  have bp' := power.trans hw
  exact ⟨(Nat.one_le_two_pow).trans_lt bp', bp', by omega,
    Nat.size_le.mpr hc, Nat.size_le.mpr hn, bp.trans bp'⟩

theorem positiveCeiling_meets {w b : ℕ} {p : Program} {f bl : ℕ}
    (placed : p.procs[f]? = some (positiveCeiling bl))
    (bitLengthPlaced : p.procs[bl]? = some Std.bitLength) :
    Meets w p f ((ceilingSpec false w b).withCost fun _ _ => 12 * b + 150) := by
  have bitsCorrect := Std.bitLength_meets (w := w) bitLengthPlaced
  sep_enter ⟨cap, n, e⟩
  have hc : cap < 2 ^ b := by assumption
  have hn : n < 2 ^ b := by assumption
  have hw : 2 ^ (2 * b + 2) < 2 ^ w := by assumption
  have bounds := word_bounds hc hn hw
  by_cases zero : n = 0
  · subst n
    sep_run
    all_goals simp [readout_pos]
  · by_cases large : cap.size ≤ e
    · have expected : readout cap n (e : ℤ) = cap + 1 := by
        change readout cap n (.ofNat e) = _
        rw [readout_pos, ite_eq_right zero, ite_eq_left large]
      sep_run
      all_goals simp_all only [Bool.false_eq_true, ite_false, expected]
      all_goals omega
    · have productBound := BoundedDyadicCeiling.positive_intermediate_lt hn hc large
      have productWord : n * 2 ^ e < 2 ^ w := productBound.2.trans_le
        ((Nat.pow_le_pow_right (by decide) (by omega : b + b ≤ 2 * b + 2)).trans hw.le)
      have baseBound : 2 ^ e < 2 ^ w :=
        (Nat.pow_lt_pow_right (by decide) productBound.1).trans bounds.2.1
      have expected : readout cap n (e : ℤ) =
          if n * 2 ^ e ≤ cap then n * 2 ^ e else cap + 1 := by
        change readout cap n (.ofNat e) = _
        rw [readout_pos, ite_eq_right zero, ite_eq_right large]
      sep_run
      all_goals simp only [Nat.one_shiftLeft] at *
      all_goals first
        | omega
        | (change _ = readout cap n (.ofNat e)
           rw [readout_pos, ite_eq_right zero, ite_eq_right large]
           split_ifs <;> omega)

theorem negativeCeiling_meets {w b : ℕ} {p : Program} {f bl : ℕ}
    (placed : p.procs[f]? = some (negativeCeiling bl))
    (bitLengthPlaced : p.procs[bl]? = some Std.bitLength) :
    Meets w p f ((ceilingSpec true w b).withCost fun _ _ => 12 * b + 150) := by
  have bitsCorrect := Std.bitLength_meets (w := w) bitLengthPlaced
  sep_enter ⟨cap, n, e⟩
  have hc : cap < 2 ^ b := by assumption
  have hn : n < 2 ^ b := by assumption
  have hw : 2 ^ (2 * b + 2) < 2 ^ w := by assumption
  have bounds := word_bounds hc hn hw
  by_cases zero : n = 0
  · subst n
    sep_run
    all_goals simp [readout_neg]
  · by_cases large : n.size ≤ e + 1
    · have expected : readout cap n (.negSucc e) = if 1 ≤ cap then 1 else cap + 1 := by
        simp only [readout_neg, ite_eq_right zero, ite_eq_left large]
      sep_run
      all_goals simp_all [expected]
      all_goals omega
    · have intermediates := BoundedDyadicCeiling.negative_intermediate_lt hn large
      have baseBound : 2 ^ (e + 1) < 2 ^ w := intermediates.2.1.trans bounds.2.1
      have sumBound : n + 2 ^ (e + 1) < 2 ^ w := by
        have budget : 2 ^ (b + 1) ≤ 2 ^ (2 * b + 2) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at budget
        omega
      have quotientBound := Nat.div_le_self (n + 2 ^ (e + 1) - 1) (2 ^ (e + 1))
      have expected : readout cap n (.negSucc e) =
          if (n + 2 ^ (e + 1) - 1) / 2 ^ (e + 1) ≤ cap then
            (n + 2 ^ (e + 1) - 1) / 2 ^ (e + 1) else cap + 1 := by
        simp only [readout_neg, ite_eq_right zero, ite_eq_right large,
          Sequential.IntegerUpdates.ceilDiv]
      sep_run
      all_goals simp only [Nat.one_shiftLeft] at *
      all_goals first
        | omega
        | (simp_all only [Bool.true_eq, ite_true, expected] <;>
            first | omega | (split_ifs <;> omega))

theorem positiveCeiling_noRand (bl : ℕ) : (positiveCeiling bl).NoRand := by
  simp [positiveCeiling, Stmt.NoRand]

theorem negativeCeiling_noRand (bl : ℕ) : (negativeCeiling bl).NoRand := by
  simp [negativeCeiling, Stmt.NoRand]

/-- Both signed cases and their bit-length subroutine are closed in this program. -/
def ceilingProgram : Program :=
  ⟨[positiveCeiling 2, negativeCeiling 2, Std.bitLength]⟩

theorem ceilingProgram_meets (negative : Bool) (w b : ℕ) :
    Meets w ceilingProgram (if negative then 1 else 0)
      ((ceilingSpec negative w b).withCost fun _ _ => 12 * b + 150) := by
  cases negative
  · exact positiveCeiling_meets (p := ceilingProgram) (f := 0) (bl := 2)
      (by rfl) (by rfl)
  · exact negativeCeiling_meets (p := ceilingProgram) (f := 1) (bl := 2)
      (by rfl) (by rfl)

theorem ceilingProgram_meetsO (negative : Bool) (w b : ℕ) :
    MeetsO w ceilingProgram (if negative then 1 else 0)
      (ceilingSpec negative w b) (fun _ _ => b + 1) :=
  MeetsO.of_meets (ceilingProgram_meets negative w b) (by wram_dominated)

theorem ceilingProgram_deterministic : ceilingProgram.IsDeterministic := by
  intro body belongs
  change body ∈ [positiveCeiling 2, negativeCeiling 2, Std.bitLength] at belongs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl
  · exact positiveCeiling_noRand 2
  · exact negativeCeiling_noRand 2
  · decide

end BuyAtBulkTight.Execution.BoundedDyadicMachine

#print axioms BuyAtBulkTight.Execution.BoundedDyadicMachine.positiveCeiling_meets
#print axioms BuyAtBulkTight.Execution.BoundedDyadicMachine.negativeCeiling_meets
#print axioms BuyAtBulkTight.Execution.BoundedDyadicMachine.ceilingProgram_meetsO
#print axioms BuyAtBulkTight.Execution.BoundedDyadicMachine.ceilingProgram_deterministic
