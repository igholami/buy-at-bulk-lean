import BuyAtBulkTight.Tariff.RationalMachineOps

/-! The three-counter traversal of a dense compact transport tensor. The
innermost counter is advanced first; the two carries are ordinary conditional
RAM instructions. No division or uncharged integer operation is used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.CloneCounter
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def block : Block := .seq (.op (.incr 8 8))
  (.branch (.addrLT 8 10) .skip
    (.seq (.op (.addrConst 8 0)) (.seq (.op (.incr 7 7))
      (.branch (.addrLT 7 10) .skip
        (.seq (.op (.addrConst 7 0)) (.op (.incr 6 6)))))))

def result (m : Memory ℚ) : Memory ℚ :=
  let a := m.putIndex 8 (m.index 8+1)
  if m.index 8+1 < m.index 10 then a else
  let b := a.putIndex 8 0
  let c := b.putIndex 7 (m.index 7+1)
  if m.index 7+1 < m.index 10 then c else
  (c.putIndex 7 0).putIndex 6 (m.index 6+1)

theorem block_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    ∃ cost, Eval (Bounded B) block m cost (result m) ∧ cost ≤ 7 := by
  let a := m.putIndex 8 (m.index 8+1)
  have stepA : Eval (Bounded B) (.op (.incr 8 8)) m 1 a := increment m safe 8 8
  by_cases first : m.index 8+1 < m.index 10
  · have test : (Cond.addrLT 8 10).test a = true := by
      simp [Cond.test, a, Memory.putIndex, first]
    refine ⟨3, ?_, by decide⟩
    simpa only [block, result, first, ↓reduceIte] using
      stepA.seq (Eval.branchTrue test (Eval.skip stepA.safe_end))
  · have test : (Cond.addrLT 8 10).test a = false := by
      simp [Cond.test, a, Memory.putIndex, first]
    let b := a.putIndex 8 0
    have stepB : Eval (Bounded B) (.op (.addrConst 8 0)) a 1 b :=
      .op stepA.safe_end stepA.safe_end (fun _ => rfl)
    let c := b.putIndex 7 (m.index 7+1)
    have stepC : Eval (Bounded B) (.op (.incr 7 7)) b 1 c := by
      simpa [c, b, a, Memory.putIndex] using increment b stepB.safe_end 7 7
    by_cases second : m.index 7+1 < m.index 10
    · have testC : (Cond.addrLT 7 10).test c = true := by
        simp [Cond.test, c, b, a, Memory.putIndex, second]
      refine ⟨6, ?_, by decide⟩
      simpa only [block, result, first, second, ↓reduceIte] using
        stepA.seq (Eval.branchFalse test
          (stepB.seq (stepC.seq (Eval.branchTrue testC (Eval.skip stepC.safe_end)))))
    · have testC : (Cond.addrLT 7 10).test c = false := by
        simp [Cond.test, c, b, a, Memory.putIndex, second]
      let d := c.putIndex 7 0
      have stepD : Eval (Bounded B) (.op (.addrConst 7 0)) c 1 d :=
        .op stepC.safe_end stepC.safe_end (fun _ => rfl)
      have stepE : Eval (Bounded B) (.op (.incr 6 6)) d 1 (d.putIndex 6 (m.index 6+1)) := by
        simpa [d, c, b, a, Memory.putIndex] using increment d stepD.safe_end 6 6
      refine ⟨7, ?_, by decide⟩
      simpa only [block, result, first, second, ↓reduceIte] using
        stepA.seq (Eval.branchFalse test
          (stepB.seq (stepC.seq (Eval.branchFalse testC (stepD.seq stepE)))))

theorem data (m : Memory ℚ) : (result m).data = m.data := by
  unfold result
  split_ifs <;> rfl

theorem frame (m : Memory ℚ) (j : ℕ) (n6 : j ≠ 6) (n7 : j ≠ 7) (n8 : j ≠ 8) :
    (result m).index j = m.index j := by
  unfold result
  split_ifs <;> simp only [Memory.putIndex, Function.update_of_ne n6,
    Function.update_of_ne n7, Function.update_of_ne n8]

def rank (n i a b : ℕ) : ℕ := (i*n+a)*n+b

theorem rank_next (m : Memory ℚ) (positive : 0 < m.index 10)
    (a : m.index 7 < m.index 10) (b : m.index 8 < m.index 10) :
    rank (m.index 10) ((result m).index 6) ((result m).index 7) ((result m).index 8) =
      rank (m.index 10) (m.index 6) (m.index 7) (m.index 8) + 1 := by
  by_cases first : m.index 8+1 < m.index 10
  · simp [result, first, rank, Memory.putIndex, Nat.add_assoc]
  · have eb : m.index 8+1 = m.index 10 := by omega
    by_cases second : m.index 7+1 < m.index 10
    · simp only [result, first, second, ↓reduceIte, Memory.putIndex,
        Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 7),
        Function.update_of_ne (by decide : (6 : ℕ) ≠ 8),
        Function.update_of_ne (by decide : (7 : ℕ) ≠ 8),
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 7)]
      unfold rank
      nlinarith
    · have ea : m.index 7+1 = m.index 10 := by omega
      simp only [result, first, second, ↓reduceIte, Memory.putIndex,
        Function.update_self, Function.update_of_ne (by decide : (7 : ℕ) ≠ 6),
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 6),
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 7)]
      unfold rank
      nlinarith

theorem counters (m : Memory ℚ) (positive : 0 < m.index 10)
    (a : m.index 7 < m.index 10) (b : m.index 8 < m.index 10) :
    (result m).index 6 ≤ m.index 6+1 ∧
      (result m).index 7 < m.index 10 ∧ (result m).index 8 < m.index 10 := by
  unfold result
  split_ifs <;> simp_all [Memory.putIndex] <;> omega

theorem rank_injective {n i a b j c d : ℕ}
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (equal : rank n i a b = rank n j c d) : i = j ∧ a = c ∧ b = d := by
  have pos : 0 < n := by omega
  have last := congrArg (· % n) equal
  simp only [rank, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at last
  have pair : i*n+a = j*n+c := by
    unfold rank at equal
    rw [last] at equal
    exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel equal)
  have middle := congrArg (· % n) pair
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at middle
  rw [middle] at pair
  exact ⟨Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel pair), middle, last⟩

end BuyAtBulkTight.Tariff.RationalMachine.CloneCounter

#print axioms BuyAtBulkTight.Tariff.RationalMachine.CloneCounter.block_correct
