import BuyAtBulkTight.WordRam.SparseCSRProgram
import BuyAtBulkTight.WordRam.InputEncoding

/-! The concrete sparse constructor fits the paper's input-length word
parameter.  The logarithm retains the request count only through h*r;
there is no bound on h in terms of r. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

theorem paperSparseCSR_size (inputBits n m h : ℕ) (requests : 0 < h) :
    n + m + 2 ≤ 2 ^ wordLength inputBits ((n + m) * h) := by
  have product : n + m ≤ (n + m) * h := by nlinarith
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + (n + m) * h)
  change 2 + inputBits + (n + m) * h ≤ 2 ^ wordLength inputBits ((n + m) * h) at words
  omega

theorem paperSparseCSR_words (inputBits n m h : ℕ) (requests : 0 < h) :
    (n + m + 2) * (n + m + 2) < 2 ^ (2 * wordLength inputBits ((n + m) * h) + 1) ∧
      4 * m + 5 < 2 ^ (wordLength inputBits ((n + m) * h) + 3) ∧
      2 * (4 * m + 4) < 2 ^ (wordLength inputBits ((n + m) * h) + 4) := by
  have size := paperSparseCSR_size inputBits n m h requests
  have square := Nat.mul_le_mul size size
  have positive := Nat.two_pow_pos (wordLength inputBits ((n + m) * h))
  have powers :
      2 ^ (2 * wordLength inputBits ((n + m) * h) + 1) =
        2 * (2 ^ wordLength inputBits ((n + m) * h)) ^ 2 := by
    rw [pow_add, show 2 * wordLength inputBits ((n + m) * h) =
      wordLength inputBits ((n + m) * h) * 2 by omega, pow_mul]
    ring
  rw [powers, pow_add, pow_add]
  norm_num only [Nat.reducePow]
  constructor
  · nlinarith
  · constructor <;> omega

theorem paperSparseCSR_log (inputBits n m h : ℕ) (requests : 0 < h) :
    Nat.clog 2 (4 * m + 4) ≤ wordLength inputBits ((n + m) * h) + 3 ∧
      Nat.clog 2 (4 * m + 5) ≤ wordLength inputBits ((n + m) * h) + 3 := by
  have bounded := (paperSparseCSR_words inputBits n m h requests).2.1
  exact ⟨Nat.clog_le_of_le_pow (by omega), Nat.clog_le_of_le_pow bounded.le⟩

theorem paperSparseCSR_cost (inputBits n m h : ℕ) (requests : 0 < h) :
    sparseCSRCost n m ≤
      20000 * (n + m + 1) * (wordLength inputBits ((n + m) * h) + 1) := by
  have logs := paperSparseCSR_log inputBits n m h requests
  have first := Nat.mul_le_mul_left (4 * m + 4) logs.1
  have second := Nat.mul_le_mul_right (n + m + 2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 60 logs.2) 250)
  unfold sparseCSRCost buildCSRCost adjacencyIntervalCost _root_.WordRAM.Std.msortCost
  norm_num only [Nat.reduceAdd, Nat.reduceMul]
  nlinarith only [first, second, Nat.zero_le n, Nat.zero_le m,
    Nat.zero_le (wordLength inputBits ((n + m) * h)),
    Nat.zero_le (n * wordLength inputBits ((n + m) * h)),
    Nat.zero_le (m * wordLength inputBits ((n + m) * h))]

/-- Existing input records and all five constructor buffers use this many
cells.  Dijkstra's later workspace is accounted for separately. -/
def sparseCSRStorage (n m : ℕ) : ℕ := 2 * m + 3 * (4 * m + 4) + 2 * (n + m + 2)

theorem sparseCSRStorage_le (n m : ℕ) : sparseCSRStorage n m ≤ 16 * (n + m + 1) := by
  unfold sparseCSRStorage
  omega

#print axioms paperSparseCSR_cost
#print axioms paperSparseCSR_words

end BuyAtBulkTight.WordRam
