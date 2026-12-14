import BuyAtBulkTight.Execution.HeavyChainClampMachine

/-!
# Closed construction of endpoint-query descriptor arrays

The procedure scans the collected intervals for their physical common ancestor, clamps
and reverses the first side, and clamps the second side. It writes the actual arrays and
returns their represented length. The caller needs neither an LCA oracle nor an
externally supplied expanded-path length.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

wram_def endpoints (intersector writer : Nat) (fromPtr, m, toPtr, n, lowOut, highOut, directionOut) {
  ancestor := intersector(fromPtr, m, toPtr, n)
  cut := ancestor - 1
  leftLength := writer(fromPtr, m, cut, 1, lowOut, highOut, directionOut)
  rightLength := writer(toPtr, n, cut, 0, lowOut + m, highOut + m, directionOut + m)
  return leftLength + rightLength
}

def endpointSpec (w : Nat) :
    Spec (List Interval × List Interval × List Nat × List Nat × List Nat) where
  pre := fun (ds, es, oldLow, oldHigh, oldDirection) args =>
    ⨆ (fromPtr : Nat) (toPtr : Nat) (lowOut : Nat) (highOut : Nat) (directionOut : Nat),
    ⌜args = [fromPtr, ds.length, toPtr, es.length, lowOut, highOut, directionOut] ∧
      oldLow.length = ds.length + es.length ∧ oldHigh.length = ds.length + es.length ∧
      oldDirection.length = ds.length + es.length ∧ fromPtr + 3 * ds.length < 2 ^ w ∧
      toPtr + 3 * es.length < 2 ^ w ∧
      lowOut + oldLow.length < 2 ^ w ∧ highOut + oldHigh.length < 2 ^ w ∧
      directionOut + oldDirection.length < 2 ^ w ∧
      (∀ d ∈ ds, d.low ≤ d.high ∧ d.high < 2 ^ w) ∧
      (∀ e ∈ es, e.low ≤ e.high ∧ e.high < 2 ^ w) ∧
      total ds + total es < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list fromPtr (encode ds) * Assn.list toPtr (encode es) *
      Assn.list lowOut oldLow * Assn.list highOut oldHigh * Assn.list directionOut oldDirection
  post := fun (ds, es, _, _, _) args value =>
    ⨆ (fromPtr : Nat) (toPtr : Nat) (lowOut : Nat) (highOut : Nat) (directionOut : Nat),
    let out := clampedPair (intersectionMaximum ds es - 1) ds es
    ⌜args = [fromPtr, ds.length, toPtr, es.length, lowOut, highOut, directionOut] ∧ value = total out⌝ *
      Assn.list fromPtr (encode ds) * Assn.list toPtr (encode es) *
      Assn.list lowOut (lows out) * Assn.list highOut (highs out) * Assn.list directionOut (directions out)

theorem endpoints_meets {w : Nat} {program : Program} {proc intersector row writer : Nat}
    (hp : program.procs[proc]? = some (endpoints intersector writer))
    (hi : program.procs[intersector]? = some (scanPairs row))
    (hr : program.procs[row]? = some scanRow)
    (hw : program.procs[writer]? = some writeClamped) :
    Meets w program proc ((endpointSpec w).withCost
      fun x _ => x.1.length * (100 * x.2.1.length + 400) + 200 * x.2.1.length + 200) := by
  have hintersection := scanPairs_meets (w := w) hi hr
  have hwriter := writeClamped_meets (w := w) hw
  sep_enter ⟨ds, es, oldLow, oldHigh, oldDirection⟩ with
    hlenLow hlenHigh hlenDirection hroomD hroomE hroomLow hroomHigh hroomDirection
    hvaluesD hvaluesE htotal hcap
  let threshold := intersectionMaximum ds es - 1
  have hboundD : ∀ d ∈ ds, d.low < 2 ^ w ∧ d.high < 2 ^ w :=
    fun d hd => ⟨(hvaluesD d hd).1.trans_lt (hvaluesD d hd).2, (hvaluesD d hd).2⟩
  have hboundE : ∀ e ∈ es, e.low < 2 ^ w ∧ e.high < 2 ^ w :=
    fun e he => ⟨(hvaluesE e he).1.trans_lt (hvaluesE e he).2, (hvaluesE e he).2⟩
  have hancestor := intersectionMaximum_lt (ds := ds) (Nat.two_pow_pos w)
    (fun e he => (hvaluesE e he).2)
  have hthreshold : threshold < 2 ^ w := by dsimp [threshold]; omega
  have hleft := total_preparedDescriptors_le (fun d hd => (hvaluesD d hd).1) true threshold
  have hright := total_preparedDescriptors_le (fun e he => (hvaluesE e he).1) false threshold
  have houtTotal : total (preparedDescriptors true threshold ds) +
      total (preparedDescriptors false threshold es) < 2 ^ w := by omega
  sep_apply split_list lowOut (xs := oldLow) (n := ds.length) (by omega)
  sep_apply split_list highOut (xs := oldHigh) (n := ds.length) (by omega)
  sep_apply split_list directionOut (xs := oldDirection) (n := ds.length) (by omega)
  sep_step from (ds, es)
  sep_step
  sep_step from (ds, true, threshold, oldLow.take ds.length, oldHigh.take ds.length,
    oldDirection.take ds.length)
  sep_step from (es, false, threshold, oldLow.drop ds.length, oldHigh.drop ds.length,
    oldDirection.drop ds.length)
  simp only [endpointSpec, Spec.withCost, clampedPair, lows, highs, directions,
    List.map_append, Assn.list_append, List.length_map, preparedDescriptors_length,
    total, List.sum_append]
  sep_run
  all_goals simp_all only [threshold, total]

def endpointProgram : Program := ⟨[endpoints 1 3, scanPairs 2, scanRow, writeClamped]⟩

theorem endpointProgram_correct (w : Nat) :
    Meets w endpointProgram 0 ((endpointSpec w).withCost
      fun x _ => x.1.length * (100 * x.2.1.length + 400) + 200 * x.2.1.length + 200) :=
  endpoints_meets (intersector := 1) (row := 2) (writer := 3)
    (by simp [endpointProgram]) (by simp [endpointProgram])
    (by simp [endpointProgram]) (by simp [endpointProgram])

theorem endpointProgram_deterministic : endpointProgram.IsDeterministic := by
  simp [endpointProgram, Program.IsDeterministic, endpoints, scanPairs, scanRow,
    writeClamped, forRange, forUp, Stmt.NoRand]

/-- The specialized postcondition fixes the arrays consumed by `compactProgram`. -/
def treeEndpointSpec (w : Nat) (tree : Tree) (fromSteps toSteps : List Bool)
    (oldLow oldHigh oldDirection : List Nat) : Spec Unit where
  pre := fun _ args => (endpointSpec w).pre
    (descriptors tree fromSteps, descriptors tree toSteps, oldLow, oldHigh, oldDirection) args
  post := fun _ args value =>
    ⨆ (fromPtr : Nat) (toPtr : Nat) (lowOut : Nat) (highOut : Nat) (directionOut : Nat),
    let out := treeQueryDescriptors tree fromSteps toSteps
    ⌜args = [fromPtr, (descriptors tree fromSteps).length, toPtr, (descriptors tree toSteps).length,
        lowOut, highOut, directionOut] ∧ value = total out⌝ *
      Assn.list fromPtr (encode (descriptors tree fromSteps)) *
      Assn.list toPtr (encode (descriptors tree toSteps)) * Assn.list lowOut (lows out) *
      Assn.list highOut (highs out) * Assn.list directionOut (directions out)

theorem treeEndpointProgram_correct {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree) (w : Nat)
    (oldLow oldHigh oldDirection : List Nat) :
    Meets w endpointProgram 0
      ((treeEndpointSpec w tree fromSteps toSteps oldLow oldHigh oldDirection).withCost
        fun _ _ => 900 * (Nat.log 2 tree.numNodes + 1) ^ 2) := by
  obtain ⟨body, hbody, hcorrect⟩ := endpointProgram_correct w
  have hh : Meets w endpointProgram 0
      ((treeEndpointSpec w tree fromSteps toSteps oldLow oldHigh oldDirection).withCost
        fun _ _ => (descriptors tree fromSteps).length *
          (100 * (descriptors tree toSteps).length + 400) +
          200 * (descriptors tree toSteps).length + 200) := by
    refine ⟨body, hbody, fun _ args => ?_⟩
    simpa only [treeEndpointSpec, endpointSpec, Spec.withCost, treeQueryDescriptors] using
      hcorrect (descriptors tree fromSteps, descriptors tree toSteps, oldLow, oldHigh, oldDirection) args
  apply hh.withCost_mono
  intro _ _
  have hf := descriptors_count_log fromRoute heavy
  have ht := descriptors_count_log toRoute heavy
  have hp := Nat.mul_le_mul hf (Nat.add_le_add_right (Nat.mul_le_mul_left 100 ht) 400)
  nlinarith [Nat.zero_le (Nat.log 2 tree.numNodes)]

end BuyAtBulkTight.Execution.HeavyTree.Chain
