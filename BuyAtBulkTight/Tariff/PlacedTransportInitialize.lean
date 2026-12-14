import BuyAtBulkTight.Tariff.PlacedTransportStep

/-! Initialize the actual tensor traversal registers, preserving all encoded
flow data, copy proportions, parent-map cells and dimension headers. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def initializeBlock : Block := .seq (.op (.addrConst 4 0))
  (.seq (.op (.addrConst 6 0)) (.seq (.op (.addrConst 7 0)) (.op (.addrConst 8 0))))

def initialized (m : Memory ℚ) : Memory ℚ :=
  (((m.putIndex 4 0).putIndex 6 0).putIndex 7 0).putIndex 8 0

theorem initialize_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) initializeBlock m 4 (initialized m) := by
  have a : Eval (Bounded B) (.op (.addrConst 4 0)) m 1 (m.putIndex 4 0) :=
    .op safe safe (fun _ => rfl)
  have b : Eval (Bounded B) (.op (.addrConst 6 0)) (m.putIndex 4 0) 1
      ((m.putIndex 4 0).putIndex 6 0) := .op a.safe_end a.safe_end (fun _ => rfl)
  have c : Eval (Bounded B) (.op (.addrConst 7 0)) ((m.putIndex 4 0).putIndex 6 0) 1
      (((m.putIndex 4 0).putIndex 6 0).putIndex 7 0) := .op b.safe_end b.safe_end (fun _ => rfl)
  have d : Eval (Bounded B) (.op (.addrConst 8 0)) (((m.putIndex 4 0).putIndex 6 0).putIndex 7 0) 1
      (initialized m) := .op c.safe_end c.safe_end (fun _ => rfl)
  exact a.seq (b.seq (c.seq d))

theorem initialized_data (m : Memory ℚ) : (initialized m).data = m.data := rfl

theorem initialized_frame (m : Memory ℚ) (j : ℕ) (low : 9 ≤ j) :
    (initialized m).index j = m.index j := by
  have n4 : j ≠ 4 := by omega
  have n6 : j ≠ 6 := by omega
  have n7 : j ≠ 7 := by omega
  have n8 : j ≠ 8 := by omega
  simp only [initialized, Memory.putIndex, Function.update_of_ne n4,
    Function.update_of_ne n6, Function.update_of_ne n7, Function.update_of_ne n8]

theorem initialized_zero (m : Memory ℚ) : (initialized m).index 4 = 0 ∧
    (initialized m).index 6 = 0 ∧ (initialized m).index 7 = 0 ∧ (initialized m).index 8 = 0 := by
  simp [initialized, Memory.putIndex]

theorem initialized_stable {D : Data} {B : ℕ} {m : Memory ℚ} (encoding : Encoding D B m) :
    Stable D B m (initialized m) := by
  refine ⟨(initialize_correct m (3+10*B) encoding.safe).safe_end, ?_,
    fun j low _ => initialized_frame m j low,
    fun j low => initialized_frame m j (by omega), fun _ _ _ => rfl⟩
  intro j
  by_cases j4 : j.val = 4
  · simp [initialized, Memory.putIndex, j4]
  by_cases j6 : j.val = 6
  · simp [initialized, Memory.putIndex, j6]
  by_cases j7 : j.val = 7
  · simp [initialized, Memory.putIndex, j7]
  by_cases j8 : j.val = 8
  · simp [initialized, Memory.putIndex, j8]
  simpa only [initialized, Memory.putIndex, Function.update_of_ne j4,
    Function.update_of_ne j6, Function.update_of_ne j7, Function.update_of_ne j8] using
    encoding.small_indices j

theorem initialized_invariant {D : Data} {B : ℕ} {m : Memory ℚ}
    (encoding : Encoding D B m) (positive : 0 < D.clones) :
    Invariant D B m D.entries (initialized m) := by
  have zeros := initialized_zero m
  refine ⟨initialized_stable encoding, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zeros.2.1]; exact Nat.zero_le _
  · rw [zeros.2.2.1]; exact positive
  · rw [zeros.2.2.2]; exact positive
  · simp [position, CloneCounter.rank, zeros.2.1, zeros.2.2.1, zeros.2.2.2]
  · intro i a b less
    simp [position, CloneCounter.rank, zeros.2.1, zeros.2.2.1, zeros.2.2.2] at less

end BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport
