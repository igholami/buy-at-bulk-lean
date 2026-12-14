import BuyAtBulkTight.Tariff.RationalMachineOps

/-! The exact comparison/update block for a rational maximum scan. Index 6
stores the best index, with the input length in index 10 as the empty sentinel.
Scalar 0 is the current best value and scalar 1 the new candidate. Equal values
keep the earlier candidate. Index 16 records the selected flag-cell address. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

def takeCandidate : Block := .seq (.op (.copy 0 1))
  (.seq (.op (.addrCopy 6 7)) (.op (.addrCopy 16 5)))

def taken (m : Memory ℚ) : Memory ℚ :=
  ((m.putData 0 (m.data 1)).putIndex 6 (m.index 7)).putIndex 16 (m.index 5)

theorem takeCandidate_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) takeCandidate m 3 (taken m) := by
  have first : Eval (Bounded B) (.op (.copy 0 1)) m 1 (m.putData 0 (m.data 1)) :=
    .op safe (safe.putData _ _ (safe 1)) (fun _ => rfl)
  have second := indexCopy _ first.safe_end 6 7
  have third := indexCopy _ second.safe_end 16 5
  exact first.seq (second.seq third)

def compareCandidate : Block := .branch (.addrLT 6 10)
  (.branch (.scalarLT 0 1) takeCandidate .skip) takeCandidate

def compared (m : Memory ℚ) : Memory ℚ :=
  if m.index 6 < m.index 10 then
    if m.data 0 < m.data 1 then taken m else m
  else taken m

theorem compareCandidate_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    ∃ cost, cost ≤ 7 ∧ Eval (Bounded B) compareCandidate m cost (compared m) := by
  by_cases present : m.index 6 < m.index 10
  · have test : (Cond.addrLT 6 10).test m = true := by
      simp only [Cond.test, present, decide_true]
    by_cases better : m.data 0 < m.data 1
    · have value : (Cond.scalarLT 0 1).test m = true := by
        simp only [Cond.test, better, decide_true]
      have run := Eval.branchTrue (b := takeCandidate) test
        (Eval.branchTrue (b := .skip) value (takeCandidate_correct m B safe))
      exact ⟨7, le_rfl, by simpa only [compareCandidate, compared, present, better, ↓reduceIte] using run⟩
    · have value : (Cond.scalarLT 0 1).test m = false := by
        simp only [Cond.test, better, decide_false]
      have run := Eval.branchTrue (b := takeCandidate) test
        (Eval.branchFalse (a := takeCandidate) value (.skip safe))
      exact ⟨3, by decide, by simpa only [compareCandidate, compared, present, better, ↓reduceIte] using run⟩
  · have test : (Cond.addrLT 6 10).test m = false := by
      simp only [Cond.test, present, decide_false]
    have run := Eval.branchFalse (a := .branch (.scalarLT 0 1) takeCandidate .skip) test
      (takeCandidate_correct m B safe)
    exact ⟨4, by decide, by simpa only [compareCandidate, compared, present, ↓reduceIte] using run⟩

theorem compared_data_frame (m : Memory ℚ) (j : ℕ) (outside : j ≠ 0) :
    (compared m).data j = m.data j := by
  unfold compared
  split_ifs <;> simp only [taken, Memory.putIndex, Memory.putData, Function.update_of_ne outside]

theorem compared_index_frame (m : Memory ℚ) (j : ℕ) (first : j ≠ 6) (second : j ≠ 16) :
    (compared m).index j = m.index j := by
  unfold compared
  split_ifs <;> simp only [taken, Memory.putIndex, Memory.putData,
    Function.update_of_ne first, Function.update_of_ne second]

def choose {h : ℕ} (z : Fin h → ℚ) (current : Option (Fin h)) (candidate : Fin h) : Option (Fin h) :=
  match current with
  | none => some candidate
  | some best => if z best < z candidate then some candidate else some best

def bestCode {h : ℕ} (current : Option (Fin h)) : ℕ := (current.map Fin.val).getD h
def bestValue {h : ℕ} (z : Fin h → ℚ) (current : Option (Fin h)) : ℚ := (current.map z).getD 0

theorem compared_best {h : ℕ} (z : Fin h → ℚ) (current : Option (Fin h))
    (candidate : Fin h) (m : Memory ℚ)
    (size : m.index 10 = h) (code : m.index 6 = bestCode current)
    (best : m.data 0 = bestValue z current) (next : m.index 7 = candidate.val)
    (value : m.data 1 = z candidate) :
    (compared m).index 6 = bestCode (choose z current candidate) ∧
      (compared m).data 0 = bestValue z (choose z current candidate) := by
  cases current with
  | none =>
    simp only [bestCode, Option.map_none, Option.getD_none] at code
    simp only [compared, code, size, lt_self_iff_false, ↓reduceIte, taken, Memory.putIndex,
      Memory.putData, Function.update_of_ne (by decide : (6 : ℕ) ≠ 16), Function.update_self,
      next, value, choose, bestCode, bestValue, Option.map_some, Option.getD_some, and_self]
  | some previous =>
    simp only [bestCode, Option.map_some, Option.getD_some] at code
    simp only [bestValue, Option.map_some, Option.getD_some] at best
    simp only [compared, code, size, previous.isLt, ↓reduceIte, best, value, choose]
    by_cases better : z previous < z candidate
    · simp only [better, ↓reduceIte, taken, Memory.putIndex, Memory.putData,
        Function.update_of_ne (by decide : (6 : ℕ) ≠ 16), Function.update_self,
        next, value, bestCode, bestValue, Option.map_some, Option.getD_some, and_self]
    · simp only [better, ↓reduceIte, code, best, bestCode, bestValue,
        Option.map_some, Option.getD_some, and_self]

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.compareCandidate_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.compared_best
