import BuyAtBulkTight.Tariff.RationalMachineOps

/-! Four actual instructions read two scalars, perform a product or a
subtraction, and store the resulting compact-flow coordinate. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.BinaryCoordinate
open OAI.Optimization.LinearProgramming RAM RAM.Block

inductive Mode where
  | product
  | difference
  deriving DecidableEq

def Mode.value : Mode → ℚ → ℚ → ℚ
  | .product, a, b => a*b
  | .difference, a, b => a-b

def Mode.instruction : Mode → Instr
  | .product => .mul 2 0 1
  | .difference => .sub 2 0 1

def block (mode : Mode) : Block := .seq (.op (.load 0 6))
  (.seq (.op (.load 1 7)) (.seq (.op mode.instruction) (.op (.store 8 2))))

def value (mode : Mode) (m : Memory ℚ) : ℚ := mode.value (m.data (m.index 6)) (m.data (m.index 7))
def loaded (m : Memory ℚ) : Memory ℚ :=
  (m.putData 0 (m.data (m.index 6))).putData 1 (m.data (m.index 7))
def result (mode : Mode) (m : Memory ℚ) : Memory ℚ :=
  ((loaded m).putData 2 (value mode m)).putData (m.index 8) (value mode m)

theorem value_bits (mode : Mode) (a b : ℚ) (B : ℕ) (ha : ratBits a ≤ B) (hb : ratBits b ≤ B) :
    ratBits (mode.value a b) ≤ 3+10*B := by
  cases mode with
  | product => have bound := PrimalDual.ratBits_mul_le a b; dsimp [Mode.value]; omega
  | difference => have bound := PrimalDual.ratBits_sub_le a b; dsimp [Mode.value]; omega

theorem block_correct (mode : Mode) (m : Memory ℚ) (B : ℕ) (safe : Bounded (3+10*B) m)
    (left : 3 ≤ m.index 6) (right : 3 ≤ m.index 7)
    (leftBits : ratBits (m.data (m.index 6)) ≤ B) (rightBits : ratBits (m.data (m.index 7)) ≤ B) :
    Eval (Bounded (3+10*B)) (block mode) m 4 (result mode m) := by
  have first := load m safe 0 6
  have readRight : (m.putData 0 (m.data (m.index 6))).data (m.index 7) = m.data (m.index 7) := by
    exact Function.update_of_ne (by omega : m.index 7 ≠ 0) _ _
  have second : Eval (Bounded (3+10*B)) (.op (.load 1 7))
      (m.putData 0 (m.data (m.index 6))) 1 (loaded m) := by
    have call := load (m.putData 0 (m.data (m.index 6))) first.safe_end 1 7
    change Eval (Bounded (3+10*B)) (.op (.load 1 7)) _ 1
      ((m.putData 0 (m.data (m.index 6))).putData 1
        ((m.putData 0 (m.data (m.index 6))).data (m.index 7))) at call
    rw [readRight] at call
    exact call
  have readLeft : (loaded m).data 0 = m.data (m.index 6) := by simp [loaded, Memory.putData]
  have readRight' : (loaded m).data 1 = m.data (m.index 7) := by simp [loaded, Memory.putData]
  have bits : ratBits (value mode m) ≤ 3+10*B := value_bits mode _ _ B leftBits rightBits
  have work : Eval (Bounded (3+10*B)) (.op mode.instruction) (loaded m) 1
      ((loaded m).putData 2 (value mode m)) := by
    apply Eval.op second.safe_end (second.safe_end.putData _ _ bits)
    intro pc
    cases mode <;> simp only [Mode.instruction, execInstr, Memory.atPC, State.putData,
      readLeft, readRight', value, Mode.value, Memory.putData]
  have write := store _ work.safe_end 8 2
  have loadedIndex : (loaded m).index = m.index := rfl
  simpa only [block, result, Memory.putData, Function.update_self, loadedIndex] using first.seq (second.seq (work.seq write))

theorem result_output (mode : Mode) (m : Memory ℚ) : (result mode m).data (m.index 8) = value mode m := by
  simp only [result, Memory.putData, Function.update_self]

theorem result_index (mode : Mode) (m : Memory ℚ) : (result mode m).index = m.index := rfl

theorem result_frame (mode : Mode) (m : Memory ℚ) (j : ℕ) (low : 3 ≤ j) (different : j ≠ m.index 8) :
    (result mode m).data j = m.data j := by
  have n0 : j ≠ 0 := by omega
  have n1 : j ≠ 1 := by omega
  have n2 : j ≠ 2 := by omega
  simp only [result, loaded, Memory.putData, Function.update_of_ne different,
    Function.update_of_ne n0, Function.update_of_ne n1, Function.update_of_ne n2]

end BuyAtBulkTight.Tariff.RationalMachine.BinaryCoordinate

#print axioms BuyAtBulkTight.Tariff.RationalMachine.BinaryCoordinate.block_correct
