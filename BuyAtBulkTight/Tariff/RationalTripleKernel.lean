import BuyAtBulkTight.Tariff.RationalMachineOps
import BuyAtBulkTight.Tariff.CompactCloneFlow

/-! The six-instruction rational multiplication kernel used for cloned
transport coordinates. It loads the three factors from the actual input
memory, computes their product, and writes the indicated output cell. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def scalarProduct : Block :=
  .seq (.op (.mul 0 0 1)) (.seq (.op (.mul 0 0 2)) (.op (.store 3 0)))

def scalarResult (m : Memory ℚ) : Memory ℚ :=
  let first := m.putData 0 (m.data 0 * m.data 1)
  let second := first.putData 0 (m.data 0 * m.data 1 * m.data 2)
  second.putData (m.index 3) (m.data 0 * m.data 1 * m.data 2)

theorem scalarProduct_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (3+10*B) m)
    (a : ratBits (m.data 0) ≤ B) (b : ratBits (m.data 1) ≤ B)
    (c : ratBits (m.data 2) ≤ B) :
    Eval (Bounded (3+10*B)) scalarProduct m 3 (scalarResult m) := by
  let first := m.putData 0 (m.data 0 * m.data 1)
  let second := first.putData 0 (m.data 0 * m.data 1 * m.data 2)
  have firstBits : ratBits (m.data 0 * m.data 1) ≤ 3+10*B := by
    have bound := PrimalDual.ratBits_mul_le (m.data 0) (m.data 1)
    omega
  have firstRun := multiply m safe 0 0 1 firstBits
  have product : first.data 0 * first.data 2 = m.data 0 * m.data 1 * m.data 2 := by
    simp [first, Memory.putData]
  have secondBits : ratBits (first.data 0 * first.data 2) ≤ 3+10*B := by
    rw [product]
    exact triple_product_bits _ _ _ B a b c
  have secondRun : Eval (Bounded (3+10*B)) (.op (.mul 0 0 2)) first 1 second := by
    simpa only [product] using multiply first firstRun.safe_end 0 0 2 secondBits
  have lastRun := store second secondRun.safe_end 3 0
  have value : second.data 0 = m.data 0 * m.data 1 * m.data 2 := by
    simp [second, Memory.putData]
  have index : second.index 3 = m.index 3 := rfl
  have combined := firstRun.seq (secondRun.seq lastRun)
  simpa only [scalarProduct, scalarResult, value, index, first, second] using combined

theorem scalarResult_index (m : Memory ℚ) : (scalarResult m).index = m.index := rfl

theorem scalarResult_output (m : Memory ℚ) :
    (scalarResult m).data (m.index 3) = m.data 0 * m.data 1 * m.data 2 := by
  simp [scalarResult, Memory.putData]

theorem scalarResult_frame (m : Memory ℚ) (j : ℕ) (zero : j ≠ 0)
    (output : j ≠ m.index 3) : (scalarResult m).data j = m.data j := by
  simp only [scalarResult, Memory.putData, Function.update_of_ne output,
    Function.update_of_ne zero]

def tripleProduct : Block :=
  .seq (.op (.load 0 0)) (.seq (.op (.load 1 1)) (.seq (.op (.load 2 2)) scalarProduct))

def loaded (m : Memory ℚ) : Memory ℚ :=
  ((m.putData 0 (m.data (m.index 0))).putData 1 (m.data (m.index 1))).putData 2
    (m.data (m.index 2))

def tripleResult (m : Memory ℚ) : Memory ℚ := scalarResult (loaded m)

theorem tripleProduct_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded (3+10*B) m)
    (addr : ∀ i < 3, 3 ≤ m.index i)
    (bits : ∀ i < 3, ratBits (m.data (m.index i)) ≤ B) :
    Eval (Bounded (3+10*B)) tripleProduct m 6 (tripleResult m) := by
  let first := m.putData 0 (m.data (m.index 0))
  let second := first.putData 1 (m.data (m.index 1))
  have step1 := load m safe 0 0
  have read1 : first.data (first.index 1) = m.data (m.index 1) := by
    have different : m.index 1 ≠ 0 := by have := addr 1 (by decide); omega
    simp only [first, Memory.putData, Function.update_of_ne different]
  have step2 : Eval (Bounded (3+10*B)) (.op (.load 1 1)) first 1 second := by
    simpa only [read1] using load first step1.safe_end 1 1
  have read2 : second.data (second.index 2) = m.data (m.index 2) := by
    have ne0 : m.index 2 ≠ 0 := by have := addr 2 (by decide); omega
    have ne1 : m.index 2 ≠ 1 := by have := addr 2 (by decide); omega
    simp only [second, first, Memory.putData, Function.update_of_ne ne1,
      Function.update_of_ne ne0]
  have step3 : Eval (Bounded (3+10*B)) (.op (.load 2 2)) second 1 (loaded m) := by
    simpa only [read2, loaded, first, second] using load second step2.safe_end 2 2
  have values : ∀ i < 3, (loaded m).data i = m.data (m.index i) := by
    intro i less
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp [loaded, Memory.putData]
  have run := scalarProduct_correct (loaded m) B step3.safe_end
    (by rw [values 0 (by decide)]; exact bits 0 (by decide))
    (by rw [values 1 (by decide)]; exact bits 1 (by decide))
    (by rw [values 2 (by decide)]; exact bits 2 (by decide))
  exact step1.seq (step2.seq (step3.seq run))

theorem tripleResult_index (m : Memory ℚ) : (tripleResult m).index = m.index := rfl

theorem tripleResult_output (m : Memory ℚ) :
    (tripleResult m).data (m.index 3) =
      m.data (m.index 0) * m.data (m.index 1) * m.data (m.index 2) := by
  have output := scalarResult_output (loaded m)
  simpa [tripleResult, loaded, Memory.putData] using output

theorem tripleResult_frame (m : Memory ℚ) (j : ℕ) (low : 3 ≤ j)
    (output : j ≠ m.index 3) : (tripleResult m).data j = m.data j := by
  have neq0 : j ≠ 0 := by omega
  have neq1 : j ≠ 1 := by omega
  have neq2 : j ≠ 2 := by omega
  rw [tripleResult, scalarResult_frame (loaded m) j neq0 output]
  simp only [loaded, Memory.putData, Function.update_of_ne neq2,
    Function.update_of_ne neq1, Function.update_of_ne neq0]

end BuyAtBulkTight.Tariff.RationalMachine

#print axioms BuyAtBulkTight.Tariff.RationalMachine.tripleProduct_correct
