import BuyAtBulkTight.WordRam.DartKeys

/-! Executed adjacency intervals from a sorted dart-key array.  Two
verified binary searches per vertex construct its actual CSR interval. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def exactLowerIndex (lower : ℕ) (keys, count, threshold) {
  index := lower(keys, count, threshold)
  return index
}

def exactLowerIndexSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (keys, threshold) args => ⨆ (source : ℕ),
    ⌜args = [source, keys.length, threshold] ∧ keys.Pairwise (· ≤ ·) ∧ 2 < 2 ^ w⌝ * Assn.list source keys
  post := fun (keys, threshold) args value => ⨆ (source : ℕ),
    ⌜args = [source, keys.length, threshold] ∧ value = lowerIndex keys threshold⌝ * Assn.list source keys

theorem exactLowerIndex_meets {w : ℕ} {program : Program} {entry lower : ℕ}
    (placed : program.procs[entry]? = some (exactLowerIndex lower))
    (lowerPlaced : program.procs[lower]? = some Std.lowerBound) :
    Meets w program entry ((exactLowerIndexSpec w).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 40) := by
  have lowerCorrect := Std.lowerBound_meets (w := w) lowerPlaced
  sep_enter ⟨keys, threshold⟩
  sep_run
  exact lowerIndex_eq_of_spec keys threshold index h_2 h_3 h_4

def adjacencyLows (vertices : ℕ) (keys : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin vertices => lowerIndex keys (v.val * vertices)

def adjacencyHighs (vertices : ℕ) (keys : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin vertices => lowerIndex keys ((v.val + 1) * vertices)

wram_def makeAdjacencyIntervals (lower : ℕ) (keys, count, vertices, lows, highs) {
  lowValue := 0
  highValue := 0
  for v in 0 .. vertices {
    lowValue := lower(keys, count, v * vertices)
    highValue := lower(keys, count, (v + 1) * vertices)
    mem[lows + v] := lowValue
    mem[highs + v] := highValue
    lowValue := 0
    highValue := 0
  }
  return 0
}

def makeAdjacencyIntervalsSpec (w vertices : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (keys, oldLows, oldHighs) args => ⨆ (source : ℕ) (lows : ℕ) (highs : ℕ),
    ⌜args = [source, keys.length, vertices, lows, highs] ∧ oldLows.length = vertices ∧
      oldHighs.length = vertices ∧ keys.Pairwise (· ≤ ·) ∧ vertices * vertices < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source keys * Assn.list lows oldLows * Assn.list highs oldHighs
  post := fun (keys, _, _) args value => ⨆ (source : ℕ) (lows : ℕ) (highs : ℕ),
    ⌜args = [source, keys.length, vertices, lows, highs] ∧ value = 0⌝ *
      Assn.list source keys * Assn.list lows (adjacencyLows vertices keys) *
      Assn.list highs (adjacencyHighs vertices keys)

def adjacencyIntervalCost (vertices arcs : ℕ) : ℕ :=
  (60 * Nat.clog 2 (arcs + 1) + 250) * vertices + 100

theorem makeAdjacencyIntervals_meets {w vertices : ℕ} {program : Program} {entry lower search : ℕ}
    (placed : program.procs[entry]? = some (makeAdjacencyIntervals lower))
    (lowerPlaced : program.procs[lower]? = some (exactLowerIndex search))
    (searchPlaced : program.procs[search]? = some Std.lowerBound) :
    Meets w program entry ((makeAdjacencyIntervalsSpec w vertices).withCost
      fun x _ => adjacencyIntervalCost vertices x.1.length) := by
  have lowerCorrect := exactLowerIndex_meets (w := w) lowerPlaced searchPlaced
  sep_enter ⟨keys, oldLows, oldHighs⟩
  have lowLength : oldLows.length = vertices := by assumption
  have highLength : oldHighs.length = vertices := by assumption
  have square : vertices * vertices < 2 ^ w := by assumption
  have newLowLength : (adjacencyLows vertices keys).length = vertices := List.length_ofFn
  have newHighLength : (adjacencyHighs vertices keys).length = vertices := List.length_ofFn
  sep_step
  sep_step
  sep_for fun v => ⟨[source, keys.length, vertices, lows, highs, 0, 0, v], v ≤ vertices,
    (60 * Nat.clog 2 (keys.length + 1) + 220) * (vertices - v) + 30,
    [Assn.list source keys,
      Assn.list lows ((adjacencyLows vertices keys).take v ++ oldLows.drop v),
      Assn.list highs ((adjacencyHighs vertices keys).take v ++ oldHighs.drop v)]⟩
  · have lowProduct : v * vertices < 2 ^ w :=
      (Nat.mul_le_mul_right vertices hhi.le).trans_lt square
    have highProduct : (v + 1) * vertices < 2 ^ w :=
      (Nat.mul_le_mul_right vertices hhi).trans_lt square
    have lowBufferLength : ((adjacencyLows vertices keys).take v ++ oldLows.drop v).length = vertices := by
      simp only [List.length_append, List.length_take, List.length_drop, newLowLength, lowLength]
      omega
    have highBufferLength : ((adjacencyHighs vertices keys).take v ++ oldHighs.drop v).length = vertices := by
      simp only [List.length_append, List.length_take, List.length_drop, newHighLength, highLength]
      omega
    have creditStep : ((60 * Nat.clog 2 (keys.length + 1) + 220 : ℕ) : ℤ) * (vertices - v) =
        ((60 * Nat.clog 2 (keys.length + 1) + 220 : ℕ) : ℤ) * (vertices - (v + 1)) +
        (60 * Nat.clog 2 (keys.length + 1) + 220 : ℕ) := by
      push_cast
      nlinarith
    sep_run
    all_goals first
      | (push_cast at *; nlinarith)
      | (apply Std.set_take_append_drop (by omega) (by omega)
         simp_all only [adjacencyLows, adjacencyHighs, List.getElem_ofFn])
  · sep_run
    all_goals rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
  · unfold adjacencyIntervalCost
    simp only [Nat.sub_zero]
    push_cast
    nlinarith

#print axioms exactLowerIndex_meets
#print axioms makeAdjacencyIntervals_meets

end BuyAtBulkTight.WordRam
