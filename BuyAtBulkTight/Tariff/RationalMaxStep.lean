import BuyAtBulkTight.Tariff.RationalMaxCompare

/-! One exact array visit in the rational maximum scan. Used entries are
skipped by reading their actual index-bank flag. Source, flag, and scan
pointers advance on every visit. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

def visit : Block := .seq (.op (.load 1 4)) compareCandidate
def loaded (m : Memory ℚ) : Memory ℚ := m.putData 1 (m.data (m.index 4))
def visited (m : Memory ℚ) : Memory ℚ := compared (loaded m)

theorem visit_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    ∃ cost, cost ≤ 8 ∧ Eval (Bounded B) visit m cost (visited m) := by
  have read := load m safe 1 4
  obtain ⟨cost, bound, run⟩ := compareCandidate_correct (loaded m) B read.safe_end
  exact ⟨1+cost, by omega, read.seq run⟩

theorem visited_data_frame (m : Memory ℚ) (j : ℕ) (first : j ≠ 0) (second : j ≠ 1) :
    (visited m).data j = m.data j := by
  unfold visited
  rw [compared_data_frame _ j first]
  exact Function.update_of_ne second _ _

theorem visited_index_frame (m : Memory ℚ) (j : ℕ) (first : j ≠ 6) (second : j ≠ 16) :
    (visited m).index j = m.index j := compared_index_frame _ j first second

def advance : Block := .seq (.op (.incr 4 4))
  (.seq (.op (.incr 5 5)) (.op (.incr 7 7)))

def advanced (m : Memory ℚ) : Memory ℚ :=
  ((m.putIndex 4 (m.index 4+1)).putIndex 5 (m.index 5+1)).putIndex 7 (m.index 7+1)

theorem advance_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) advance m 3 (advanced m) := by
  have first := increment m safe 4 4
  have second := increment _ first.safe_end 5 5
  have third := increment _ second.safe_end 7 7
  exact first.seq (second.seq third)

theorem advanced_data (m : Memory ℚ) : (advanced m).data = m.data := rfl

theorem advanced_pointers (m : Memory ℚ) :
    (advanced m).index 4 = m.index 4+1 ∧ (advanced m).index 5 = m.index 5+1 ∧
      (advanced m).index 7 = m.index 7+1 := by
  simp [advanced, Memory.putIndex]

theorem advanced_frame (m : Memory ℚ) (j : ℕ) (four : j ≠ 4)
    (five : j ≠ 5) (seven : j ≠ 7) : (advanced m).index j = m.index j := by
  simp only [advanced, Memory.putIndex, Function.update_of_ne four,
    Function.update_of_ne five, Function.update_of_ne seven]

def flagged (m : Memory ℚ) : Memory ℚ := m.putIndex 3 (m.index (m.index 5))

def step : Block := .seq (.op (.addrLoad 3 5))
  (.seq (.branch (.addrLT 3 14) visit .skip) advance)

def stepResult (m : Memory ℚ) : Memory ℚ :=
  advanced (if m.index (m.index 5) = 0 then visited (flagged m) else flagged m)

theorem step_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) (one : m.index 14 = 1) :
    ∃ cost, cost ≤ 14 ∧ Eval (Bounded B) step m cost (stepResult m) := by
  have flag := indexLoad m safe 3 5
  have read : (flagged m).index 3 = m.index (m.index 5) := by simp [flagged, Memory.putIndex]
  have bound : (flagged m).index 14 = 1 := by simpa [flagged, Memory.putIndex] using one
  by_cases unused : m.index (m.index 5) = 0
  · have test : (Cond.addrLT 3 14).test (flagged m) = true := by
      simp only [Cond.test, read, bound, unused, Nat.zero_lt_one, decide_true]
    obtain ⟨cost, count, run⟩ := visit_correct (flagged m) B flag.safe_end
    have branch := Eval.branchTrue (b := .skip) test run
    have increment := advance_correct _ B branch.safe_end
    refine ⟨1+((1+cost+1)+3), by omega, ?_⟩
    simpa only [step, stepResult, unused, ↓reduceIte] using flag.seq (branch.seq increment)
  · have test : (Cond.addrLT 3 14).test (flagged m) = false := by
      simp only [Cond.test, read, bound, Nat.lt_one_iff, unused, decide_false]
    have branch := Eval.branchFalse (a := visit) test (.skip flag.safe_end)
    have increment := advance_correct _ B branch.safe_end
    refine ⟨5, by decide, ?_⟩
    simpa only [step, stepResult, unused, ↓reduceIte] using flag.seq (branch.seq increment)

theorem stepResult_pointers (m : Memory ℚ) :
    (stepResult m).index 4 = m.index 4+1 ∧
      (stepResult m).index 5 = m.index 5+1 ∧
      (stepResult m).index 7 = m.index 7+1 := by
  unfold stepResult
  split_ifs
  · obtain ⟨a,b,c⟩ := advanced_pointers (visited (flagged m))
    simpa only [visited_index_frame _ 4 (by decide) (by decide),
      visited_index_frame _ 5 (by decide) (by decide),
      visited_index_frame _ 7 (by decide) (by decide), flagged, Memory.putIndex,
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 3)] using And.intro a (And.intro b c)
  · simpa [flagged, Memory.putIndex] using advanced_pointers (flagged m)

theorem stepResult_data_frame (m : Memory ℚ) (j : ℕ) (low : 2 ≤ j) :
    (stepResult m).data j = m.data j := by
  unfold stepResult
  split_ifs
  · rw [advanced_data, visited_data_frame _ j (by omega) (by omega)]
    rfl
  · rfl

theorem stepResult_index_frame (m : Memory ℚ) (j : ℕ)
    (outside : j < 3 ∨ (7 < j ∧ j ≠ 16)) :
    (stepResult m).index j = m.index j := by
  have three : j ≠ 3 := by omega
  have four : j ≠ 4 := by omega
  have five : j ≠ 5 := by omega
  have six : j ≠ 6 := by omega
  have seven : j ≠ 7 := by omega
  have sixteen : j ≠ 16 := by omega
  unfold stepResult
  split_ifs
  · rw [advanced_frame _ j four five seven, visited_index_frame _ j six sixteen]
    exact Function.update_of_ne three _ _
  · rw [advanced_frame _ j four five seven]
    exact Function.update_of_ne three _ _

theorem stepResult_best {h : ℕ} (z : Fin h → ℚ) (current : Option (Fin h))
    (candidate : Fin h) (m : Memory ℚ)
    (size : m.index 10 = h) (code : m.index 6 = bestCode current)
    (best : m.data 0 = bestValue z current) (next : m.index 7 = candidate.val)
    (value : m.data (m.index 4) = z candidate) :
    let selected := if m.index (m.index 5) = 0 then choose z current candidate else current
    (stepResult m).index 6 = bestCode selected ∧
      (stepResult m).data 0 = bestValue z selected := by
  dsimp only
  by_cases unused : m.index (m.index 5) = 0
  · have effect := compared_best z current candidate (loaded (flagged m))
      (by simpa [loaded, flagged, Memory.putData, Memory.putIndex] using size)
      (by simpa [loaded, flagged, Memory.putData, Memory.putIndex] using code)
      (by simpa [loaded, flagged, Memory.putData, Memory.putIndex] using best)
      (by simpa [loaded, flagged, Memory.putData, Memory.putIndex] using next)
      (by simpa [loaded, flagged, Memory.putData, Memory.putIndex] using value)
    simpa only [stepResult, unused, ↓reduceIte, visited, advanced_data,
      advanced_frame _ 6 (by decide) (by decide) (by decide)] using effect
  · simp only [stepResult, unused, ↓reduceIte, advanced_data,
      advanced_frame _ 6 (by decide) (by decide) (by decide), flagged, Memory.putIndex,
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 3), code, best, and_self]

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.step_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.stepResult_best
