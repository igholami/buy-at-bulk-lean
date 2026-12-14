import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.RAMCount
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PrimalDual.Bits

/-! Scalar-size-preserving instruction rules for the actual rational RAM.
All rules below execute one ordinary instruction. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def Bounded (B : ℕ) (m : Memory ℚ) : Prop := ∀ i, ratBits (m.data i) ≤ B

theorem Bounded.mono {B C : ℕ} {m : Memory ℚ} (h : Bounded B m) (le : B ≤ C) :
    Bounded C m := fun i => (h i).trans le

theorem Bounded.putData {B : ℕ} {m : Memory ℚ} (h : Bounded B m)
    (dst : ℕ) (value : ℚ) (bits : ratBits value ≤ B) : Bounded B (m.putData dst value) := by
  intro i
  by_cases same : i = dst
  · simpa [Memory.putData, same] using bits
  · simpa [Memory.putData, Function.update_of_ne same] using h i

theorem Bounded.putIndex {B : ℕ} {m : Memory ℚ} (h : Bounded B m)
    (dst value : ℕ) : Bounded B (m.putIndex dst value) := h

theorem load {B : ℕ} (m : Memory ℚ) (safe : Bounded B m) (dst addr : ℕ) :
    Eval (Bounded B) (.op (.load dst addr)) m 1
      (m.putData dst (m.data (m.index addr))) :=
  .op safe (safe.putData _ _ (safe _)) (fun _ => rfl)

theorem store {B : ℕ} (m : Memory ℚ) (safe : Bounded B m) (addr src : ℕ) :
    Eval (Bounded B) (.op (.store addr src)) m 1
      (m.putData (m.index addr) (m.data src)) :=
  .op safe (safe.putData _ _ (safe _)) (fun _ => rfl)

theorem multiply {B : ℕ} (m : Memory ℚ) (safe : Bounded B m) (dst left right : ℕ)
    (bits : ratBits (m.data left * m.data right) ≤ B) :
    Eval (Bounded B) (.op (.mul dst left right)) m 1
      (m.putData dst (m.data left * m.data right)) :=
  .op safe (safe.putData _ _ bits) (fun _ => rfl)

theorem divide {B : ℕ} (m : Memory ℚ) (safe : Bounded B m) (dst left right : ℕ)
    (nonzero : m.data right ≠ 0) (bits : ratBits (m.data left / m.data right) ≤ B) :
    Eval (Bounded B) (.op (.div dst left right)) m 1
      (m.putData dst (m.data left / m.data right)) := by
  apply Eval.op safe (safe.putData _ _ bits)
  intro pc
  simp only [execInstr, Memory.atPC, nonzero, ↓reduceIte]
  rfl

theorem indexLoad {B : ℕ} (m : Memory ℚ) (safe : Bounded B m) (dst addr : ℕ) :
    Eval (Bounded B) (.op (.addrLoad dst addr)) m 1
      (m.putIndex dst (m.index (m.index addr))) :=
  .op safe (safe.putIndex _ _) (fun _ => rfl)

theorem increment {B : ℕ} (m : Memory ℚ) (safe : Bounded B m) (dst src : ℕ) :
    Eval (Bounded B) (.op (.incr dst src)) m 1
      (m.putIndex dst (m.index src + 1)) :=
  .op safe (safe.putIndex _ _) (fun _ => rfl)

theorem indexCopy {B : ℕ} (m : Memory ℚ) (safe : Bounded B m) (dst src : ℕ) :
    Eval (Bounded B) (.op (.addrCopy dst src)) m 1
      (m.putIndex dst (m.index src)) :=
  .op safe (safe.putIndex _ _) (fun _ => rfl)

theorem triple_product_bits (a b c : ℚ) (B : ℕ)
    (first : ratBits a ≤ B) (second : ratBits b ≤ B) (third : ratBits c ≤ B) :
    ratBits (a * b * c) ≤ 3 + 10 * B := by
  have one := PrimalDual.ratBits_mul_le a b
  have two := PrimalDual.ratBits_mul_le (a*b) c
  omega

end BuyAtBulkTight.Tariff.RationalMachine
