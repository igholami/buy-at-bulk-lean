import BuyAtBulkTight.Execution.HeavyChainEndpointMachine
import BuyAtBulkTight.Execution.CompactReporterProgram

/-!
# Closed endpoint query followed by output-sensitive path reporting

The executed builder computes both oriented descriptor arrays and their expanded
length. The very same arrays and returned length are then passed to the actual compact
last-occurrence reporter. All fourteen procedures are linked to their verified bodies.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.LastOccurrence
open BuyAtBulkTight.Execution.OccurrenceKeys
open BuyAtBulkTight.Execution.IntervalOccurrence
open WordRAM WordRAM.Sep

structure QueryInput where
  base : List Nat
  fromIntervals : List Interval
  toIntervals : List Interval
  oldLow : List Nat
  oldHigh : List Nat
  oldDirection : List Nat
  oldOutput : List Nat
  maximum : Nat

def QueryInput.result (x : QueryInput) : List Interval :=
  clampedPair (intersectionMaximum x.fromIntervals x.toIntervals - 1)
    x.fromIntervals x.toIntervals

@[simp] theorem QueryInput.result_length (x : QueryInput) :
    x.result.length = x.fromIntervals.length + x.toIntervals.length := by
  simp [QueryInput.result, clampedPair]

theorem QueryInput.result_valid (x : QueryInput)
    (hf : ∀ d ∈ x.fromIntervals, d.Valid x.base)
    (ht : ∀ d ∈ x.toIntervals, d.Valid x.base) :
    ∀ d ∈ x.result, d.Valid x.base := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact preparedDescriptors_valid hf true _ d hd
  · exact preparedDescriptors_valid ht false _ d hd

wram_def queryReport (builder reporter : Nat)
    (a, n, fromPtr, fromCount, toPtr, toCount, lowOut, highOut, directionOut, index, out) {
  span := builder(fromPtr, fromCount, toPtr, toCount, lowOut, highOut, directionOut)
  count := fromCount + toCount
  written := reporter(a, n, lowOut, highOut, directionOut, count, span, index, out)
  return written
}

def queryReportSpec (w : Nat) : Spec QueryInput where
  pre := fun x args =>
    ⨆ (a : Nat) (fromPtr : Nat) (toPtr : Nat) (lowOut : Nat) (highOut : Nat)
      (directionOut : Nat) (index : Nat) (out : Nat),
    ⌜args = [a, x.base.length, fromPtr, x.fromIntervals.length, toPtr, x.toIntervals.length,
        lowOut, highOut, directionOut, index, out] ∧
      x.oldLow.length = x.fromIntervals.length + x.toIntervals.length ∧
      x.oldHigh.length = x.fromIntervals.length + x.toIntervals.length ∧
      x.oldDirection.length = x.fromIntervals.length + x.toIntervals.length ∧
      x.oldOutput.length = (indexedErase (expand x.base x.result)).length ∧
      (∀ d ∈ x.fromIntervals, d.Valid x.base) ∧ (∀ d ∈ x.toIntervals, d.Valid x.base) ∧
      (∀ v ∈ x.base, v ≤ x.maximum) ∧
      fromPtr + 3 * x.fromIntervals.length < 2 ^ w ∧
      toPtr + 3 * x.toIntervals.length < 2 ^ w ∧
      lowOut + x.oldLow.length < 2 ^ w ∧ highOut + x.oldHigh.length < 2 ^ w ∧
      directionOut + x.oldDirection.length < 2 ^ w ∧
      x.fromIntervals.length + x.toIntervals.length < 2 ^ w ∧
      total x.fromIntervals + total x.toIntervals < 2 ^ w ∧
      (x.maximum + 1) * (x.base.length + 1) < 2 ^ w ∧ 3 < 2 ^ w ∧
      out + x.oldOutput.length < 2 ^ w⌝ *
      Assn.list a x.base * Assn.list fromPtr (encode x.fromIntervals) *
      Assn.list toPtr (encode x.toIntervals) * Assn.list lowOut x.oldLow *
      Assn.list highOut x.oldHigh * Assn.list directionOut x.oldDirection *
      Assn.list index (sorted x.base) * Assn.list out x.oldOutput
  post := fun x args value =>
    ⨆ (a : Nat) (fromPtr : Nat) (toPtr : Nat) (lowOut : Nat) (highOut : Nat)
      (directionOut : Nat) (index : Nat) (out : Nat),
    ⌜args = [a, x.base.length, fromPtr, x.fromIntervals.length, toPtr, x.toIntervals.length,
        lowOut, highOut, directionOut, index, out] ∧
      value = (indexedErase (expand x.base x.result)).length⌝ *
      Assn.list a x.base * Assn.list fromPtr (encode x.fromIntervals) *
      Assn.list toPtr (encode x.toIntervals) * Assn.list lowOut (lows x.result) *
      Assn.list highOut (highs x.result) * Assn.list directionOut (directions x.result) *
      Assn.list index (sorted x.base) * Assn.list out (indexedErase (expand x.base x.result))

def queryCost (x : QueryInput) : Nat :=
  x.fromIntervals.length * (100 * x.toIntervals.length + 400) + 200 * x.toIntervals.length +
    300 + (indexedErase (expand x.base x.result)).length * reportStepCost x.base x.result

theorem queryReport_meets {w : Nat} {program : Program} {proc builder reporter : Nat}
    (hp : program.procs[proc]? = some (queryReport builder reporter))
    (hc : Meets w program builder ((endpointSpec w).withCost
      fun x _ => x.1.length * (100 * x.2.1.length + 400) + 200 * x.2.1.length + 200))
    (hr : Meets w program reporter ((compactReportSpec w).withCost
      fun x _ => (indexedErase (expand x.1 x.2.1)).length * reportStepCost x.1 x.2.1 + 30)) :
    Meets w program proc ((queryReportSpec w).withCost fun x _ => queryCost x) := by
  sep_enter x with hlenLow hlenHigh hlenDirection hlenOutput hf ht hlabels
    hfromRoom htoRoom hlowRoom hhighRoom hdirectionRoom hcount htotal hkeys hcap houtRoom
  have hbase : x.base.length < 2 ^ w := by nlinarith
  have hvaluesF : ∀ d ∈ x.fromIntervals, d.low ≤ d.high ∧ d.high < 2 ^ w :=
    fun d hd => ⟨(hf d hd).1, (hf d hd).2.trans_lt hbase⟩
  have hvaluesT : ∀ d ∈ x.toIntervals, d.low ≤ d.high ∧ d.high < 2 ^ w :=
    fun d hd => ⟨(ht d hd).1, (ht d hd).2.trans_lt hbase⟩
  have hvalid := x.result_valid hf ht
  have hlen := x.result_length
  sep_step from (x.fromIntervals, x.toIntervals, x.oldLow, x.oldHigh, x.oldDirection)
  sep_step
  sep_step from (x.base, x.result, x.oldOutput, x.maximum)
  simp only [queryReportSpec, Spec.withCost, queryCost, QueryInput.result]
  sep_run

def queryReportingProgram : Program :=
  ⟨[queryReport 1 5, endpoints 2 4, scanPairs 3, scanRow, writeClamped,
    compactReport 6 7, compactRead, compactLast 8, localLast 9 10,
    queryInterval 11, queryInterval 12, lastInInterval 13, firstInInterval 13,
    WordRAM.Std.lowerBound]⟩

theorem queryReportingProgram_correct (w : Nat) :
    Meets w queryReportingProgram 0 ((queryReportSpec w).withCost fun x _ => queryCost x) := by
  have he := endpoints_meets (w := w) (program := queryReportingProgram)
    (proc := 1) (intersector := 2) (row := 3) (writer := 4)
    (by simp [queryReportingProgram]) (by simp [queryReportingProgram])
    (by simp [queryReportingProgram]) (by simp [queryReportingProgram])
  have hr : Meets w queryReportingProgram 5 ((compactReportSpec w).withCost
      fun x _ => (indexedErase (expand x.1 x.2.1)).length * reportStepCost x.1 x.2.1 + 30) := by
    apply compactReport_meets (reader := 6) (finder := 7)
      (by simp [queryReportingProgram]) (by simp [queryReportingProgram])
    apply compactLast_meets (query := 8) (by simp [queryReportingProgram])
    exact localLast_meets (lastProc := 9) (firstProc := 10) (by simp [queryReportingProgram])
      (lastQuery_meets (intervalProc := 11) (search := 13)
        (by simp [queryReportingProgram]) (by simp [queryReportingProgram]) (by simp [queryReportingProgram]))
      (firstQuery_meets (intervalProc := 12) (search := 13)
        (by simp [queryReportingProgram]) (by simp [queryReportingProgram]) (by simp [queryReportingProgram]))
  exact queryReport_meets (builder := 1) (reporter := 5) (by simp [queryReportingProgram]) he hr

theorem queryReportingProgram_deterministic : queryReportingProgram.IsDeterministic := by
  simp [queryReportingProgram, Program.IsDeterministic, queryReport, endpoints, scanPairs,
    scanRow, writeClamped, compactReport, compactRead, compactLast, localLast, queryInterval,
    lastInInterval, firstInInterval, WordRAM.Std.lowerBound, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.HeavyTree.Chain
