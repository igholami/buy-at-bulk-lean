import BuyAtBulkTight.WordRam.ThresholdSearchProgram
import BuyAtBulkTight.WordRam.DyadicOrderKey
import BuyAtBulkTight.WordRam.SparseCSRBounds

/-! Concrete bisection and word bounds from the raw input length.  Searching
the integer key range costs O(w) graph tests; no array proportional to the
possibly enormous dyadic exponent or key range is allocated. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def paperThresholdUpper (inputBits : ℕ) : ℕ := (2 * paperKeyBias inputBits + 37) * 2 ^ 36 - 1

def paperThresholdWordBits (inputBits problemSize : ℕ) : ℕ := 2 * wordLength inputBits problemSize + 60

theorem paperThresholdUpper_succ (inputBits : ℕ) :
    paperThresholdUpper inputBits + 1 = (2 * paperKeyBias inputBits + 37) * 2 ^ 36 := by
  have positive : 0 < (2 * paperKeyBias inputBits + 37) * 2 ^ 36 := by positivity
  unfold paperThresholdUpper
  omega

theorem paperThresholdUpper_log (inputBits problemSize : ℕ) :
    Nat.clog 2 (paperThresholdUpper inputBits + 1) ≤ wordLength inputBits problemSize + 44 := by
  rw [paperThresholdUpper_succ]
  exact Nat.clog_le_of_le_pow (paperKeyBudget_lt inputBits problemSize).le

theorem paperThresholdUpper_word (inputBits problemSize : ℕ) :
    paperThresholdUpper inputBits + 1 < 2 ^ paperThresholdWordBits inputBits problemSize := by
  rw [paperThresholdUpper_succ]
  exact (paperKeyBudget_lt inputBits problemSize).trans_le
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by unfold paperThresholdWordBits; omega))

theorem paperThresholdKey_le (inputBits : ℕ) (d : Dyadic)
    (exponent : d.exponent.natAbs ≤ paperKeyBias inputBits) (bits : d.mantissa.size ≤ 36) :
    d.orderKey 36 (paperKeyBias inputBits) ≤ paperThresholdUpper inputBits := by
  have bound := d.orderKey_lt 36 (paperKeyBias inputBits) exponent bits
  unfold paperThresholdUpper
  omega

theorem paperThresholdContext_space (inputBits n m h : ℕ) (requests : 0 < h)
    (context : ThresholdContext) (atZero : context.address = 0)
    (vertices : context.vertexKeys.length = n + m + 2) (arcs : context.dartKeys.length = 4 * m + 4) :
    context.input.base + 8 * context.input.vertexKeys.length + 5 * context.input.dartKeys.length + 12 <
      2 ^ paperThresholdWordBits inputBits ((n + m) * h) := by
  have size := paperSparseCSR_size inputBits n m h requests
  have scaled := Nat.mul_le_mul_left 64 size
  have first : context.input.base + 8 * context.input.vertexKeys.length + 5 * context.input.dartKeys.length + 12 <
      2 ^ (wordLength inputBits ((n + m) * h) + 6) := by
    simp only [ThresholdContext.input, atZero, vertices, arcs]
    rw [pow_add]
    norm_num only [Nat.reducePow]
    omega
  exact first.trans_le
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by unfold paperThresholdWordBits; omega))

theorem paperThresholdSearch_cost (inputBits n m h : ℕ)
    (context : ThresholdContext) (vertices : context.vertexKeys.length = n + m + 2)
    (arcs : context.dartKeys.length = 4 * m + 4) :
    thresholdSearchCost context (paperThresholdUpper inputBits) ≤
      4000000 * (n + m + 1) * (wordLength inputBits ((n + m) * h) + 1) := by
  have logarithm := paperThresholdUpper_log inputBits ((n + m) * h)
  have scaled := Nat.mul_le_mul_left (context.cost + 80) logarithm
  unfold thresholdSearchCost ThresholdContext.cost at scaled ⊢
  rw [vertices, arcs] at scaled ⊢
  nlinarith only [scaled, Nat.zero_le n, Nat.zero_le m,
    Nat.zero_le (wordLength inputBits ((n + m) * h)),
    Nat.zero_le (n * wordLength inputBits ((n + m) * h)),
    Nat.zero_le (m * wordLength inputBits ((n + m) * h))]

#print axioms paperThresholdSearch_cost
#print axioms paperThresholdUpper_word

end BuyAtBulkTight.WordRam
