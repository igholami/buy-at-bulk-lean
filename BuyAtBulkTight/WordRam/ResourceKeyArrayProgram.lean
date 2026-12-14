import BuyAtBulkTight.WordRam.PackedDyadicKeyProgram
import BuyAtBulkTight.External.WordRAM.Std.Array

/-! Construction of the whole request-specific resource-key array from the
stored rounded buying and length codes and the request's stored demand code.
All records are read and written by the program and charged in its cost. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def resourceKeyTable (buying lengths : List ℕ) (demand bias : ℕ) : List ℕ :=
  List.zipWith (fun b l => resourceKeyCode bias b l demand) buying lengths

theorem resourceKeyTable_length (buying lengths : List ℕ) (demand bias : ℕ)
    (sameLength : lengths.length = buying.length) :
    (resourceKeyTable buying lengths demand bias).length = buying.length := by
  simp only [resourceKeyTable, List.length_zipWith, sameLength, min_self]

wram_def makeResourceKeyArray (key : ℕ) (buying, lengths, output, count, demand, bias) {
  value := 0
  for i in 0 .. count {
    value := key(mem[buying + i], mem[lengths + i], demand, bias)
    mem[output + i] := value
    value := 0
  }
  return 0
}

def makeResourceKeyArraySpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (buyingCodes, lengthCodes, old, demand, bias) args =>
    ⨆ (buying : ℕ) (lengths : ℕ) (output : ℕ),
    ⌜args = [buying, lengths, output, buyingCodes.length, demand, bias] ∧
      lengthCodes.length = buyingCodes.length ∧ old.length = buyingCodes.length ∧
      (∀ code ∈ buyingCodes, code / 2 ^ 18 / 2 ≤ bias) ∧
      (∀ code ∈ lengthCodes, demand / 2 ^ 18 / 2 + code / 2 ^ 18 / 2 ≤ bias) ∧
      (2 * bias + 37) * 2 ^ 36 < 2 ^ w⌝ *
      Assn.list buying buyingCodes * Assn.list lengths lengthCodes * Assn.list output old
  post := fun (buyingCodes, lengthCodes, _, demand, bias) args value =>
    ⨆ (buying : ℕ) (lengths : ℕ) (output : ℕ),
    ⌜args = [buying, lengths, output, buyingCodes.length, demand, bias] ∧ value = 0⌝ *
      Assn.list buying buyingCodes * Assn.list lengths lengthCodes *
      Assn.list output (resourceKeyTable buyingCodes lengthCodes demand bias)

theorem makeResourceKeyArray_meets {w : ℕ} {program : Program} {entry key : ℕ}
    (placed : program.procs[entry]? = some (makeResourceKeyArray key))
    (keyCorrect : Meets w program key ((makeResourceKeySpec w).withCost fun _ _ => 2600)) :
    Meets w program entry ((makeResourceKeyArraySpec w).withCost fun x _ => 2700 * x.1.length + 100) := by
  sep_enter ⟨buyingCodes, lengthCodes, old, demand, bias⟩
  have sameLength : lengthCodes.length = buyingCodes.length := by assumption
  have oldLength : old.length = buyingCodes.length := by assumption
  have buyingBounds : ∀ code ∈ buyingCodes, code / 2 ^ 18 / 2 ≤ bias := by assumption
  have lengthBounds : ∀ code ∈ lengthCodes, demand / 2 ^ 18 / 2 + code / 2 ^ 18 / 2 ≤ bias := by assumption
  have tableLength := resourceKeyTable_length buyingCodes lengthCodes demand bias sameLength
  sep_step
  sep_for fun i => ⟨[buying, lengths, output, buyingCodes.length, demand, bias, 0, i],
    i ≤ buyingCodes.length, 2680 * (buyingCodes.length - i) + 30,
    [Assn.list buying buyingCodes, Assn.list lengths lengthCodes,
      Assn.list output ((resourceKeyTable buyingCodes lengthCodes demand bias).take i ++ old.drop i)]⟩
  · have lengthIndex : i < lengthCodes.length := by omega
    have buyingExponent := buyingBounds buyingCodes[i] (List.getElem_mem hhi)
    have rentalExponent := lengthBounds lengthCodes[i] (List.getElem_mem lengthIndex)
    have tableIndex : i < (resourceKeyTable buyingCodes lengthCodes demand bias).length := by omega
    have bufferLength :
        ((resourceKeyTable buyingCodes lengthCodes demand bias).take i ++ old.drop i).length = buyingCodes.length := by
      simp only [List.length_append, List.length_take, List.length_drop, tableLength, oldLength]
      omega
    sep_run
    apply Std.set_take_append_drop tableIndex (by omega)
    simpa only [resourceKeyTable, List.getElem_zipWith] using hvalue.symm
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

def resourceKeyArrayProgram : Program :=
  ⟨[makeResourceKeyArray 1, makeResourceKey 2 3, makePackedDyadicKey 5,
    makePackedProductKey 4 5, addExponentCodes, makeDyadicKey 6, Std.bitLength]⟩

theorem resourceKeyArrayProgram_meets (w : ℕ) :
    Meets w resourceKeyArrayProgram 0
      ((makeResourceKeyArraySpec w).withCost fun x _ => 2700 * x.1.length + 100) := by
  have keyCorrect : Meets w resourceKeyArrayProgram 1 ((makeResourceKeySpec w).withCost fun _ _ => 2600) :=
    makeResourceKey_meets (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  exact makeResourceKeyArray_meets (by rfl) keyCorrect

theorem resourceKeyArrayProgram_deterministic : resourceKeyArrayProgram.IsDeterministic := by
  simp [resourceKeyArrayProgram, Program.IsDeterministic, makeResourceKeyArray, makeResourceKey,
    makePackedDyadicKey, makePackedProductKey, addExponentCodes, makeDyadicKey, Std.bitLength,
    forRange, forUp, Stmt.NoRand]

#print axioms resourceKeyArrayProgram_meets

end BuyAtBulkTight.WordRam
