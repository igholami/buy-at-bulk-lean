import BuyAtBulkTight.External.WordRAM.Std.Array

/-! The actual linear-time threshold mask.  Every flag is overwritten from
the current threshold; no assumed zero-filled buffer or prior mask is used. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def thresholdFlag (threshold key : ℕ) : ℕ := if key ≤ threshold then 1 else 0

theorem thresholdFlag_one_iff (threshold key : ℕ) :
    thresholdFlag threshold key = 1 ↔ key ≤ threshold := by
  simp [thresholdFlag]

theorem thresholdFlag_zero_iff (threshold key : ℕ) :
    thresholdFlag threshold key = 0 ↔ threshold < key := by
  simp [thresholdFlag]

wram_def makeThresholdMask (keys, output, length, threshold) {
  for i in 0 .. length {
    if threshold < mem[keys + i] {
      mem[output + i] := 0
    } else {
      mem[output + i] := 1
    }
  }
  return 0
}

def makeThresholdMaskSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (keys, old, threshold) args => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, keys.length, threshold] ∧ old.length = keys.length ∧ 1 < 2 ^ w⌝ *
      Assn.list source keys * Assn.list output old
  post := fun (keys, _, threshold) args value => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, keys.length, threshold] ∧ value = 0⌝ *
      Assn.list source keys * Assn.list output (keys.map (thresholdFlag threshold))

theorem makeThresholdMask_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some makeThresholdMask) :
    Meets w program entry ((makeThresholdMaskSpec w).withCost fun x _ => 60 * x.1.length + 30) := by
  sep_enter ⟨keys, old, threshold⟩
  have oldLength : old.length = keys.length := by assumption
  sep_for fun i => ⟨[source, output, keys.length, threshold, i],
    i ≤ keys.length, 50 * (keys.length - i) + 10,
    [Assn.list source keys,
      Assn.list output ((keys.map (thresholdFlag threshold)).take i ++ old.drop i)]⟩
  · have bufferLength :
        ((keys.map (thresholdFlag threshold)).take i ++ old.drop i).length = keys.length := by
      simp only [List.length_append, List.length_take, List.length_map, List.length_drop, oldLength]
      omega
    sep_run
    all_goals
      apply Std.set_take_append_drop (by simpa only [List.length_map] using hhi)
        (by simp only [List.length_map]; omega)
      simp_all only [List.getElem_map, thresholdFlag]
      (try split_ifs) <;> omega
  · sep_run
    rw [List.take_of_length_le (by simp only [List.length_map]; omega),
      List.drop_of_length_le (by omega), List.append_nil]

theorem makeThresholdMask_meetsO {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some makeThresholdMask) :
    MeetsO w program entry (makeThresholdMaskSpec w) (fun x _ => x.1.length + 1) :=
  MeetsO.of_meets (makeThresholdMask_meets placed) (by wram_dominated)

def thresholdMaskProgram : Program := ⟨[makeThresholdMask]⟩

theorem thresholdMaskProgram_meets (w : ℕ) :
    Meets w thresholdMaskProgram 0 ((makeThresholdMaskSpec w).withCost fun x _ => 60 * x.1.length + 30) :=
  makeThresholdMask_meets (by rfl)

theorem thresholdMaskProgram_deterministic : thresholdMaskProgram.IsDeterministic := by
  simp [thresholdMaskProgram, Program.IsDeterministic, makeThresholdMask, forRange, forUp, Stmt.NoRand]

#print axioms thresholdMaskProgram_meets

end BuyAtBulkTight.WordRam
