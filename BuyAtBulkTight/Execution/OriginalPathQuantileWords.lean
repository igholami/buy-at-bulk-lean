import BuyAtBulkTight.Execution.RationalPathCostsProgram
import BuyAtBulkTight.Execution.RationalQuantileWords

/-!
# Quantile word bounds in the original resource and path input

Generated path lengths can repeat a common resource denominator. Their total
encoded size is therefore charged explicitly before applying the rational sorter.
The resulting word width is bounded by a fixed quadratic in the original scalar
bit lengths and the literal resource/path occurrence counts.
-/

namespace BuyAtBulkTight.Execution.ExactRational

def originalQuantileWordSize (prices : List Fraction) (paths : List (List Nat))
    (masses : List Fraction) (retention : Fraction) : Nat :=
  2 * paths.length * pathCostBitBound prices paths + inputBits masses +
    binaryWidth retention.numerator + binaryWidth retention.denominator + inputBits prices +
    prices.length + paths.flatten.length + 2 * paths.length + 32

def originalQuantileEncodingSize (prices : List Fraction) (paths : List (List Nat))
    (masses : List Fraction) (retention : Fraction) : Nat :=
  inputBits prices + inputBits masses + binaryWidth retention.numerator + binaryWidth retention.denominator +
    prices.length + paths.flatten.length + paths.length

theorem resourceWidth_le_originalQuantile (prices : List Fraction) (paths : List (List Nat))
    (masses : List Fraction) (retention : Fraction) :
    resourcePathWordSize prices paths ≤ originalQuantileWordSize prices paths masses retention := by
  unfold resourcePathWordSize originalQuantileWordSize
  omega

theorem generatedQuantileWidth_le_original (prices : List Fraction) (paths : List (List Nat))
    (masses : List Fraction) (retention : Fraction)
    (hvalid : ∀ path ∈ paths, ∀ i ∈ path, i < prices.length) :
    quantileWordSize (resourcePathFractions prices paths) masses retention ≤
      originalQuantileWordSize prices paths masses retention := by
  have hh := resourcePathFractions_bits prices paths hvalid
  have hlen : (resourcePathFractions prices paths).length = paths.length := by simp [resourcePathFractions]
  unfold quantileWordSize quantileInputBits originalQuantileWordSize
  rw [hlen]
  omega

theorem originalQuantileWidth_quadratic (prices : List Fraction) (paths : List (List Nat))
    (masses : List Fraction) (retention : Fraction) :
    originalQuantileWordSize prices paths masses retention ≤
      40 * (originalQuantileEncodingSize prices paths masses retention + 1) ^ 2 := by
  let B := originalQuantileEncodingSize prices paths masses retention
  have hm : paths.length ≤ B := by dsimp [B, originalQuantileEncodingSize]; omega
  have hk : pathCostBitBound prices paths ≤ B + 1 := by
    dsimp [B, originalQuantileEncodingSize, pathCostBitBound]
    omega
  have hproduct : 2 * paths.length * pathCostBitBound prices paths ≤ 2 * B * (B + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hk
  have hrest : inputBits masses + binaryWidth retention.numerator + binaryWidth retention.denominator +
      inputBits prices + prices.length + paths.flatten.length + 2 * paths.length + 32 ≤ 2 * B + 32 := by
    dsimp [B, originalQuantileEncodingSize]
    omega
  calc
    originalQuantileWordSize prices paths masses retention ≤ 2 * B * (B + 1) + 2 * B + 32 := by
      unfold originalQuantileWordSize
      omega
    _ ≤ 40 * (B + 1) ^ 2 := by nlinarith

theorem originalQuantile_address_capacity (prices : List Fraction) (paths : List (List Nat))
    (masses : List Fraction) (retention : Fraction) :
    64 * (prices.length + paths.flatten.length + paths.length + 1) <
      2 ^ originalQuantileWordSize prices paths masses retention := by
  have hh : prices.length + paths.flatten.length + paths.length + 1 <
      2 ^ (prices.length + paths.flatten.length + paths.length + 1) := Nat.lt_two_pow_self
  have hm := Nat.mul_lt_mul_of_pos_left hh (by decide : 0 < (64 : Nat))
  have he : 64 * 2 ^ (prices.length + paths.flatten.length + paths.length + 1) ≤
      2 ^ originalQuantileWordSize prices paths masses retention := by
    rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold originalQuantileWordSize; omega)
  exact hm.trans_le he

end BuyAtBulkTight.Execution.ExactRational
