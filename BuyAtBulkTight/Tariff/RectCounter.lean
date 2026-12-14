import BuyAtBulkTight.Tariff.RationalMachineOps

/-! The three-counter traversal of a rectangular coordinate array. The
innermost counter is advanced first; the two carries are ordinary conditional
RAM instructions. No division or uncharged integer operation is used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.RectCounter
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def block : Block := .seq (.op (.incr 4 4))
  (.branch (.addrLT 4 9) .skip
    (.seq (.op (.addrConst 4 0)) (.seq (.op (.incr 3 3))
      (.branch (.addrLT 3 11) .skip
        (.seq (.op (.addrConst 3 0)) (.op (.incr 0 0)))))))

def result (m : Memory ℚ) : Memory ℚ :=
  let a := m.putIndex 4 (m.index 4+1)
  if m.index 4+1 < m.index 9 then a else
  let b := a.putIndex 4 0
  let c := b.putIndex 3 (m.index 3+1)
  if m.index 3+1 < m.index 11 then c else
  (c.putIndex 3 0).putIndex 0 (m.index 0+1)

theorem block_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    ∃ cost, Eval (Bounded B) block m cost (result m) ∧ cost ≤ 7 := by
  let a := m.putIndex 4 (m.index 4+1)
  have stepA : Eval (Bounded B) (.op (.incr 4 4)) m 1 a := increment m safe 4 4
  by_cases first : m.index 4+1 < m.index 9
  · have test : (Cond.addrLT 4 9).test a = true := by
      simp [Cond.test, a, Memory.putIndex, first]
    refine ⟨3, ?_, by decide⟩
    simpa only [block, result, first, ↓reduceIte] using
      stepA.seq (Eval.branchTrue test (Eval.skip stepA.safe_end))
  · have test : (Cond.addrLT 4 9).test a = false := by
      simp [Cond.test, a, Memory.putIndex, first]
    let b := a.putIndex 4 0
    have stepB : Eval (Bounded B) (.op (.addrConst 4 0)) a 1 b :=
      .op stepA.safe_end stepA.safe_end (fun _ => rfl)
    let c := b.putIndex 3 (m.index 3+1)
    have stepC : Eval (Bounded B) (.op (.incr 3 3)) b 1 c := by
      simpa [c, b, a, Memory.putIndex] using increment b stepB.safe_end 3 3
    by_cases second : m.index 3+1 < m.index 11
    · have testC : (Cond.addrLT 3 11).test c = true := by
        simp [Cond.test, c, b, a, Memory.putIndex, second]
      refine ⟨6, ?_, by decide⟩
      simpa only [block, result, first, second, ↓reduceIte] using
        stepA.seq (Eval.branchFalse test
          (stepB.seq (stepC.seq (Eval.branchTrue testC (Eval.skip stepC.safe_end)))))
    · have testC : (Cond.addrLT 3 11).test c = false := by
        simp [Cond.test, c, b, a, Memory.putIndex, second]
      let d := c.putIndex 3 0
      have stepD : Eval (Bounded B) (.op (.addrConst 3 0)) c 1 d :=
        .op stepC.safe_end stepC.safe_end (fun _ => rfl)
      have stepE : Eval (Bounded B) (.op (.incr 0 0)) d 1 (d.putIndex 0 (m.index 0+1)) := by
        simpa [d, c, b, a, Memory.putIndex] using increment d stepD.safe_end 0 0
      refine ⟨7, ?_, by decide⟩
      simpa only [block, result, first, second, ↓reduceIte] using
        stepA.seq (Eval.branchFalse test
          (stepB.seq (stepC.seq (Eval.branchFalse testC (stepD.seq stepE)))))

theorem data (m : Memory ℚ) : (result m).data = m.data := by
  unfold result
  split_ifs <;> rfl

theorem frame (m : Memory ℚ) (j : ℕ) (n6 : j ≠ 0) (n7 : j ≠ 3) (n8 : j ≠ 4) :
    (result m).index j = m.index j := by
  unfold result
  split_ifs <;> simp only [Memory.putIndex, Function.update_of_ne n6,
    Function.update_of_ne n7, Function.update_of_ne n8]

def rank (rows cols v i j : ℕ) : ℕ := (v*rows+i)*cols+j

theorem rank_next (m : Memory ℚ) (rowsPositive : 0 < m.index 11) (colsPositive : 0 < m.index 9)
    (row : m.index 3 < m.index 11) (col : m.index 4 < m.index 9) :
    rank (m.index 11) (m.index 9) ((result m).index 0) ((result m).index 3) ((result m).index 4) =
      rank (m.index 11) (m.index 9) (m.index 0) (m.index 3) (m.index 4)+1 := by
  by_cases first : m.index 4+1 < m.index 9
  · simp [result, first, rank, Memory.putIndex, Nat.add_assoc]
  · have lastCol : m.index 4+1 = m.index 9 := by omega
    by_cases second : m.index 3+1 < m.index 11
    · simp only [result, first, second, ↓reduceIte, Memory.putIndex,
        Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      unfold rank
      nlinarith
    · have lastRow : m.index 3+1 = m.index 11 := by omega
      simp only [result, first, second, ↓reduceIte, Memory.putIndex,
        Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 0),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 0),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      unfold rank
      nlinarith

theorem counters (m : Memory ℚ) (rowsPositive : 0 < m.index 11) (colsPositive : 0 < m.index 9)
    (row : m.index 3 < m.index 11) (col : m.index 4 < m.index 9) :
    (result m).index 0 ≤ m.index 0+1 ∧
      (result m).index 3 < m.index 11 ∧ (result m).index 4 < m.index 9 := by
  unfold result
  split_ifs <;> simp_all [Memory.putIndex] <;> omega

theorem rank_injective {rows cols v i j w a b : ℕ}
    (hi : i < rows) (hj : j < cols) (ha : a < rows) (hb : b < cols)
    (equal : rank rows cols v i j = rank rows cols w a b) : v = w ∧ i = a ∧ j = b := by
  have colsPositive : 0 < cols := by omega
  have rowsPositive : 0 < rows := by omega
  have last := congrArg (· % cols) equal
  simp only [rank, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hb] at last
  have pair : v*rows+i = w*rows+a := by
    unfold rank at equal
    rw [last] at equal
    exact Nat.eq_of_mul_eq_mul_right colsPositive (Nat.add_right_cancel equal)
  have middle := congrArg (· % rows) pair
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ha] at middle
  rw [middle] at pair
  exact ⟨Nat.eq_of_mul_eq_mul_right rowsPositive (Nat.add_right_cancel pair), middle, last⟩

theorem rank_lt {rows cols V v i j : ℕ} (hv : v < V) (hi : i < rows) (hj : j < cols) :
    rank rows cols v i j < V*rows*cols := by
  have first : v*rows+i < V*rows := by
    have bound := Nat.mul_le_mul_right rows hv
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at bound
    omega
  have bound := Nat.mul_le_mul_right cols first
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at bound
  unfold rank
  omega

theorem vertex_lt_of_rank_lt {rows cols V v i j : ℕ} (less : rank rows cols v i j < V*rows*cols) :
    v < V := by
  by_contra failure
  have bound := Nat.mul_le_mul_right cols (Nat.mul_le_mul_right rows (show V ≤ v by omega))
  unfold rank at less
  have nonnegative : v*rows*cols ≤ (v*rows+i)*cols+j := by
    rw [Nat.add_mul]
    omega
  omega

end BuyAtBulkTight.Tariff.RationalMachine.RectCounter

#print axioms BuyAtBulkTight.Tariff.RationalMachine.RectCounter.block_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.RectCounter.rank_next
