import BuyAtBulkTight.Tariff.RationalMachineOps

/-! Two nested counters: index zero is the major index, index three is the
minor index, and index five is the actual minor-axis width. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.PairCounter
open OAI.Optimization.LinearProgramming RAM RAM.Block

def block : Block := .seq (.op (.incr 3 3)) (.branch (.addrLT 3 5) .skip
  (.seq (.op (.addrConst 3 0)) (.op (.incr 0 0))))

def result (m : Memory ℚ) : Memory ℚ :=
  if m.index 3+1 < m.index 5 then m.putIndex 3 (m.index 3+1)
  else (m.putIndex 3 0).putIndex 0 (m.index 0+1)

theorem block_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    ∃ cost, Eval (Bounded B) block m cost (result m) ∧ cost ≤ 4 := by
  have advance := increment m safe 3 3
  let a := m.putIndex 3 (m.index 3+1)
  by_cases inside : m.index 3+1 < m.index 5
  · have test : (Cond.addrLT 3 5).test a = true := by simp [Cond.test,a,Memory.putIndex,inside]
    refine ⟨3,?_,by decide⟩
    simpa only [block,result,inside,↓reduceIte] using advance.seq (.branchTrue test (.skip advance.safe_end))
  · have test : (Cond.addrLT 3 5).test a = false := by simp [Cond.test,a,Memory.putIndex,inside]
    have zero : Eval (Bounded B) (.op (.addrConst 3 0)) a 1 (a.putIndex 3 0) :=
      .op advance.safe_end advance.safe_end (fun _ => rfl)
    have next := increment (a.putIndex 3 0) zero.safe_end 0 0
    refine ⟨4,?_,by decide⟩
    simpa [block,result,inside,a,Memory.putIndex] using advance.seq (.branchFalse test (zero.seq next))

theorem data (m : Memory ℚ) : (result m).data = m.data := by unfold result; split_ifs <;> rfl

theorem frame (m : Memory ℚ) (k : ℕ) (ne0 : k ≠ 0) (ne3 : k ≠ 3) :
    (result m).index k = m.index k := by
  unfold result
  split_ifs <;> simp only [Memory.putIndex,Function.update_of_ne ne0,Function.update_of_ne ne3]

theorem counters (m : Memory ℚ) (positive : 0 < m.index 5) (small : m.index 3 < m.index 5) :
    (result m).index 0 ≤ m.index 0+1 ∧ (result m).index 3 < m.index 5 := by
  unfold result
  split_ifs <;> simp_all [Memory.putIndex] <;> omega

theorem rank_next (m : Memory ℚ) (positive : 0 < m.index 5) (small : m.index 3 < m.index 5) :
    (result m).index 0*m.index 5+(result m).index 3 = m.index 0*m.index 5+m.index 3+1 := by
  by_cases inside : m.index 3+1 < m.index 5
  · simp [result,inside,Memory.putIndex,Nat.add_assoc]
  · have last : m.index 3+1 = m.index 5 := by omega
    simp only [result,inside,↓reduceIte,Memory.putIndex,Function.update_self,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 0)]
    nlinarith

end BuyAtBulkTight.Tariff.RationalMachine.PairCounter

#print axioms BuyAtBulkTight.Tariff.RationalMachine.PairCounter.rank_next
