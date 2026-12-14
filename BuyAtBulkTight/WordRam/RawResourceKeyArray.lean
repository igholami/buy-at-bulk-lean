import BuyAtBulkTight.WordRam.RawResourceKeyProgram
import BuyAtBulkTight.WordRam.ResourceKeyArrayProgram

/-! The linear array producer instantiated with the actual raw-rounded
graph records.  The request's rental products use its one stored demand
code and the original once-rounded length-code array. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk _root_.WordRAM _root_.WordRAM.Sep

namespace RawGraphInput

def buyingCodes {D : GraphData} (data : RawGraphInput D) : List ℕ :=
  List.ofFn fun a => (data.buying a).code

def lengthCodes {D : GraphData} (data : RawGraphInput D) : List ℕ :=
  List.ofFn fun a => (data.length a).code

theorem keyTable_eq {D : GraphData} (data : RawGraphInput D)
    (inputBits : ℕ) (size : data.bitCount ≤ inputBits) (i : Fin D.requestCount) :
    resourceKeyTable data.buyingCodes data.lengthCodes (data.demand i).code (paperKeyBias inputBits) =
      List.ofFn (data.resourceKey inputBits i) := by
  apply List.ext_getElem
  · simp [resourceKeyTable, buyingCodes, lengthCodes]
  · intro a ha hb
    simp only [resourceKeyTable, buyingCodes, lengthCodes, List.getElem_zipWith, List.getElem_ofFn]
    exact data.resourceKeyCode_eq inputBits size i _

theorem keyArray_pre_conditions {D : GraphData} (data : RawGraphInput D)
    (inputBits problemSize : ℕ) (size : data.bitCount ≤ inputBits) (i : Fin D.requestCount) :
    (∀ code ∈ data.buyingCodes, code / 2 ^ 18 / 2 ≤ paperKeyBias inputBits) ∧
    (∀ code ∈ data.lengthCodes, (data.demand i).code / 2 ^ 18 / 2 + code / 2 ^ 18 / 2 ≤ paperKeyBias inputBits) ∧
    (2 * paperKeyBias inputBits + 37) * 2 ^ 36 < 2 ^ (wordLength inputBits problemSize + 44) := by
  refine ⟨?_, ?_, paperKeyBudget_lt inputBits problemSize⟩
  · intro code member
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp member
    exact (data.resourceCode_exponents inputBits size i a).1
  · intro code member
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp member
    exact (data.resourceCode_exponents inputBits size i a).2

def keyArraySpec {D : GraphData} (data : RawGraphInput D) (w inputBits : ℕ)
    (i : Fin D.requestCount) : Spec (List ℕ) where
  pre := fun old args => (makeResourceKeyArraySpec w).pre
    (data.buyingCodes, data.lengthCodes, old, (data.demand i).code, paperKeyBias inputBits) args
  post := fun _ args value => ⨆ (buying : ℕ) (lengths : ℕ) (output : ℕ),
    ⌜args = [buying, lengths, output, D.resourceCount, (data.demand i).code, paperKeyBias inputBits] ∧ value = 0⌝ *
      Assn.list buying data.buyingCodes * Assn.list lengths data.lengthCodes *
      Assn.list output (List.ofFn (data.resourceKey inputBits i))

theorem keyArrayProgram_meets {D : GraphData} (data : RawGraphInput D)
    (w inputBits : ℕ) (size : data.bitCount ≤ inputBits) (i : Fin D.requestCount) :
    Meets w resourceKeyArrayProgram 0
      ((data.keyArraySpec w inputBits i).withCost fun _ _ => 2700 * D.resourceCount + 100) := by
  obtain ⟨body, placed, correct⟩ := resourceKeyArrayProgram_meets w
  refine ⟨body, placed, ?_⟩
  intro old args
  have buyingLength : data.buyingCodes.length = D.resourceCount := List.length_ofFn
  simpa only [Spec.withCost, keyArraySpec, makeResourceKeyArraySpec,
    data.keyTable_eq inputBits size i, buyingLength] using
      correct (data.buyingCodes, data.lengthCodes, old, (data.demand i).code, paperKeyBias inputBits) args

end RawGraphInput

#print axioms RawGraphInput.keyTable_eq
#print axioms RawGraphInput.keyArray_pre_conditions
#print axioms RawGraphInput.keyArrayProgram_meets

end BuyAtBulkTight.WordRam
