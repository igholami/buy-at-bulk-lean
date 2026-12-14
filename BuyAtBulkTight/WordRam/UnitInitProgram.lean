import BuyAtBulkTight.WordRam.ThresholdMaskProgram

/-! Actual initialization of the unit-cost Dijkstra workspace.  Every cell
is written: costs are one, classes and stamps are zero, allowed flags come
from the current key comparison, and the queue header contains its actual
dimensions.  The unused queue storage is linear for the single cost class. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def unitInitLength (vertices arcs : ℕ) : ℕ := 4 * arcs + 6 * vertices + 9

def unitInitialWord (vertexKeys : List ℕ) (arcs threshold index : ℕ) : ℕ :=
  if index < arcs then 1
  else if index < 2 * arcs then 0
  else if index < 2 * arcs + vertexKeys.length then
    thresholdFlag threshold (vertexKeys.getD (index - 2 * arcs) 0)
  else if index = 2 * arcs + 6 * vertexKeys.length then 1
  else if index = 2 * arcs + 6 * vertexKeys.length + 1 then arcs + 1
  else if index = 2 * arcs + 6 * vertexKeys.length + 2 then vertexKeys.length + 1
  else 0

def unitInitialWords (vertexKeys : List ℕ) (arcs threshold : ℕ) : List ℕ :=
  List.ofFn fun index : Fin (unitInitLength vertexKeys.length arcs) =>
    unitInitialWord vertexKeys arcs threshold index.val

theorem unitInitialWords_length (vertexKeys : List ℕ) (arcs threshold : ℕ) :
    (unitInitialWords vertexKeys arcs threshold).length = unitInitLength vertexKeys.length arcs :=
  List.length_ofFn

theorem unitInitialWord_lt (vertexKeys : List ℕ) (arcs threshold index w : ℕ)
    (space : unitInitLength vertexKeys.length arcs < 2 ^ w) :
    unitInitialWord vertexKeys arcs threshold index < 2 ^ w := by
  unfold unitInitialWord thresholdFlag
  unfold unitInitLength at space
  split_ifs <;> omega

wram_def readUnitInitialWord (keys, vertices, arcs, threshold, index) {
  if index < arcs { return 1 }
  if index < 2 * arcs { return 0 }
  if index < 2 * arcs + vertices {
    if threshold < mem[keys + (index - 2 * arcs)] { return 0 } else { return 1 }
  }
  if index == 2 * arcs + 6 * vertices { return 1 }
  if index == 2 * arcs + 6 * vertices + 1 { return arcs + 1 }
  if index == 2 * arcs + 6 * vertices + 2 { return vertices + 1 }
  return 0
}

def readUnitInitialWordSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (vertexKeys, arcs, threshold, index) args => ⨆ (source : ℕ),
    ⌜args = [source, vertexKeys.length, arcs, threshold, index] ∧
      index < unitInitLength vertexKeys.length arcs ∧ unitInitLength vertexKeys.length arcs < 2 ^ w⌝ *
      Assn.list source vertexKeys
  post := fun (vertexKeys, arcs, threshold, index) args value => ⨆ (source : ℕ),
    ⌜args = [source, vertexKeys.length, arcs, threshold, index] ∧
      value = unitInitialWord vertexKeys arcs threshold index⌝ * Assn.list source vertexKeys

theorem readUnitInitialWord_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some readUnitInitialWord) :
    Meets w program entry ((readUnitInitialWordSpec w).withCost fun _ _ => 180) := by
  sep_enter ⟨vertexKeys, arcs, threshold, index⟩
  have space : 4 * arcs + 6 * vertexKeys.length + 9 < 2 ^ w := by assumption
  sep_run
  all_goals first
    | omega
    | (simp_all only [unitInitLength, unitInitialWord, thresholdFlag];
       (try rw [List.getD_eq_getElem _ _ (by omega)]);
       (try split_ifs) <;> first | contradiction | omega)

wram_def initializeUnitWorkspace (reader : ℕ) (keys, output, vertices, arcs, threshold) {
  count := 4 * arcs + 6 * vertices + 9
  value := 0
  for index in 0 .. count {
    value := reader(keys, vertices, arcs, threshold, index)
    mem[output + index] := value
    value := 0
  }
  return 0
}

def initializeUnitWorkspaceSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (vertexKeys, old, arcs, threshold) args => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, vertexKeys.length, arcs, threshold] ∧
      old.length = unitInitLength vertexKeys.length arcs ∧ unitInitLength vertexKeys.length arcs < 2 ^ w⌝ *
      Assn.list source vertexKeys * Assn.list output old
  post := fun (vertexKeys, _, arcs, threshold) args value => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, vertexKeys.length, arcs, threshold] ∧ value = 0⌝ *
      Assn.list source vertexKeys * Assn.list output (unitInitialWords vertexKeys arcs threshold)

theorem initializeUnitWorkspace_meets {w : ℕ} {program : Program} {entry reader : ℕ}
    (placed : program.procs[entry]? = some (initializeUnitWorkspace reader))
    (readerPlaced : program.procs[reader]? = some readUnitInitialWord) :
    Meets w program entry ((initializeUnitWorkspaceSpec w).withCost
      fun x _ => 250 * unitInitLength x.1.length x.2.2.1 + 200) := by
  have readerCorrect := readUnitInitialWord_meets (w := w) readerPlaced
  sep_enter ⟨vertexKeys, old, arcs, threshold⟩
  have oldLength : old.length = unitInitLength vertexKeys.length arcs := by assumption
  have space : unitInitLength vertexKeys.length arcs < 2 ^ w := by assumption
  have outputLength := unitInitialWords_length vertexKeys arcs threshold
  have concreteSpace : 4 * arcs + 6 * vertexKeys.length + 9 < 2 ^ w := space
  sep_run
  have countValue : count = unitInitLength vertexKeys.length arcs := hcount
  sep_for fun index => ⟨[source, output, vertexKeys.length, arcs, threshold,
    unitInitLength vertexKeys.length arcs, 0, index], index ≤ unitInitLength vertexKeys.length arcs,
    230 * (unitInitLength vertexKeys.length arcs - index) + 10,
    [Assn.list source vertexKeys, Assn.list output
      ((unitInitialWords vertexKeys arcs threshold).take index ++ old.drop index)]⟩
  · have bufferLength :
        ((unitInitialWords vertexKeys arcs threshold).take index ++ old.drop index).length =
          unitInitLength vertexKeys.length arcs := by
      simp only [List.length_append, List.length_take, List.length_drop, outputLength, oldLength]
      omega
    have valueBound := unitInitialWord_lt vertexKeys arcs threshold index w space
    sep_run
    apply Std.set_take_append_drop (by omega) (by omega)
    simp only [unitInitialWords, List.getElem_ofFn]
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

def unitInitProgram : Program := ⟨[initializeUnitWorkspace 1, readUnitInitialWord]⟩

theorem unitInitProgram_meets (w : ℕ) :
    Meets w unitInitProgram 0 ((initializeUnitWorkspaceSpec w).withCost
      fun x _ => 250 * unitInitLength x.1.length x.2.2.1 + 200) :=
  initializeUnitWorkspace_meets (by rfl) (by rfl)

theorem unitInitProgram_deterministic : unitInitProgram.IsDeterministic := by
  simp [unitInitProgram, Program.IsDeterministic, initializeUnitWorkspace, readUnitInitialWord,
    forRange, forUp, Stmt.NoRand]

#print axioms unitInitProgram_meets

end BuyAtBulkTight.WordRam
