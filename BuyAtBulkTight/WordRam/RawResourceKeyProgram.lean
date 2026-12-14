import BuyAtBulkTight.WordRam.RawDyadicKeys
import BuyAtBulkTight.WordRam.PackedDyadicKeyProgram

/-! The closed key program on the exact raw-input output records.  Every
exponent and word bound is discharged from the original input bit count. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk _root_.WordRAM _root_.WordRAM.Sep

theorem BinaryRatio.code_exponent_magnitude (q : BinaryRatio) :
    q.code / 2 ^ 18 / 2 = q.rounded.exponent.natAbs := by
  have exponent := congrArg Dyadic.exponent q.decode_code
  change signedDecode (q.code / 2 ^ 18) = q.rounded.exponent at exponent
  rw [← signedDecode_natAbs, exponent]

namespace RawGraphInput

theorem resourceCode_exponents {D : GraphData} (data : RawGraphInput D)
    (inputBits : ℕ) (size : data.bitCount ≤ inputBits)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (data.buying a).code / 2 ^ 18 / 2 ≤ paperKeyBias inputBits ∧
      (data.demand i).code / 2 ^ 18 / 2 + (data.length a).code / 2 ^ 18 / 2 ≤ paperKeyBias inputBits := by
  rw [BinaryRatio.code_exponent_magnitude, BinaryRatio.code_exponent_magnitude,
    BinaryRatio.code_exponent_magnitude]
  have bitCounts := data.coefficient_bitCount
  have buying := (data.buying a).rounded_exponent_abs
  have demand := (data.demand i).rounded_exponent_abs
  have length := (data.length a).rounded_exponent_abs
  have bSize := (bitCounts.1 a).trans size
  have dSize := (bitCounts.2.2 i).trans size
  have lSize := (bitCounts.2.1 a).trans size
  unfold paperKeyBias
  omega

theorem resourceKeyCode_eq {D : GraphData} (data : RawGraphInput D)
    (inputBits : ℕ) (size : data.bitCount ≤ inputBits)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    resourceKeyCode (paperKeyBias inputBits) (data.buying a).code
      (data.length a).code (data.demand i).code = data.resourceKey inputBits i a := by
  have exponents := data.resourceCode_exponents inputBits size i a
  rw [resourceKeyCode, packedDyadicKey_eq _ _ exponents.1,
    packedProductKey_eq _ _ _ exponents.2, BinaryRatio.decode_code,
    BinaryRatio.decode_code, BinaryRatio.decode_code]
  rfl

def keyArgs {D : GraphData} (data : RawGraphInput D) (inputBits : ℕ)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) : List ℕ :=
  [(data.buying a).code, (data.length a).code, (data.demand i).code, paperKeyBias inputBits]

def keySpec {D : GraphData} (data : RawGraphInput D) (w inputBits : ℕ) :
    Spec (Fin D.requestCount × Fin D.resourceCount) where
  pre := fun (i, a) args => (makeResourceKeySpec w).pre
    ((data.buying a).code, (data.length a).code, (data.demand i).code, paperKeyBias inputBits) args
  post := fun (i, a) args value =>
    ⌜args = data.keyArgs inputBits i a ∧ value = data.resourceKey inputBits i a⌝

theorem keySpec_pre {D : GraphData} (data : RawGraphInput D)
    (inputBits problemSize : ℕ) (size : data.bitCount ≤ inputBits)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (data.keySpec (wordLength inputBits problemSize + 44) inputBits).pre (i, a)
      (data.keyArgs inputBits i a) = Assn.emp := by
  have exponents := data.resourceCode_exponents inputBits size i a
  have budget := paperKeyBudget_lt inputBits problemSize
  change ⌜data.keyArgs inputBits i a = data.keyArgs inputBits i a ∧
    (data.buying a).code / 2 ^ 18 / 2 ≤ paperKeyBias inputBits ∧
    (data.demand i).code / 2 ^ 18 / 2 + (data.length a).code / 2 ^ 18 / 2 ≤ paperKeyBias inputBits ∧
    (2 * paperKeyBias inputBits + 37) * 2 ^ 36 < 2 ^ (wordLength inputBits problemSize + 44)⌝ = _
  simp only [exponents.1, exponents.2, budget, and_self, Assn.pure_true, Assn.one_def]

theorem keyProgram_meets {D : GraphData} (data : RawGraphInput D)
    (w inputBits : ℕ) (size : data.bitCount ≤ inputBits) :
    Meets w resourceKeyProgram 0 ((data.keySpec w inputBits).withCost fun _ _ => 2600) := by
  obtain ⟨body, placed, correct⟩ := resourceKeyProgram_meets w
  refine ⟨body, placed, ?_⟩
  rintro ⟨i, a⟩ args
  simpa only [Spec.withCost, keySpec, makeResourceKeySpec, keyArgs,
    data.resourceKeyCode_eq inputBits size i a] using
      correct ((data.buying a).code, (data.length a).code, (data.demand i).code, paperKeyBias inputBits) args

end RawGraphInput

#print axioms RawGraphInput.keySpec_pre
#print axioms RawGraphInput.keyProgram_meets

end BuyAtBulkTight.WordRam
