import BuyAtBulkTight.Execution.MarkedPrefixMachine
import BuyAtBulkTight.Execution.RationalQuantileMeaning

/-!
# Actual retained-prefix descriptors for an entire row

All original path records are read in their supplied order. Positive mass and
the computed length cutoff determine retention; a zero target suppresses every
unretained record. The caller writes one prefix length for each original path,
preserving its original record index and unchanged literal source occurrences.
The total scan cost charges all input occurrences, including unretained records.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

def retainedTarget (length mass target cutoff : Nat) : Nat :=
  if 0 < mass ∧ length ≤ cutoff then target else 0

wram_def selectMarkedTarget (length, mass, target, cutoff) {
  if mass == 0 { return 0 }
  if cutoff < length { return 0 }
  return target
}

def markedTargetSpec (w : Nat) : Spec (Nat × Nat × Nat × Nat) where
  pre := fun (length, mass, target, cutoff) args => ⌜args = [length, mass, target, cutoff] ∧ 2 < 2 ^ w⌝
  post := fun (length, mass, target, cutoff) args value =>
    ⌜args = [length, mass, target, cutoff] ∧ value = retainedTarget length mass target cutoff⌝

theorem selectMarkedTarget_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some selectMarkedTarget) :
    Meets w program proc ((markedTargetSpec w).withCost fun _ _ => 40) := by
  sep_enter ⟨length, mass, target, cutoff⟩ with hcap
  by_cases hm : 0 < mass <;> by_cases hl : length ≤ cutoff
  all_goals simp only [markedTargetSpec, Spec.withCost, retainedTarget, hm, hl,
    and_self, and_false, and_true, ite_true, ite_false]
  all_goals sep_run

structure MarkedPathRecord where
  path : List Nat
  lengthValue : Nat
  massValue : Nat

def markedRecordPrefix (prices : List Nat) (target factor cutoff : Nat) (record : MarkedPathRecord) : List Nat :=
  integerThresholdPrefix (fun v => prices.getD v 0 * factor)
    (retainedTarget record.lengthValue record.massValue target cutoff) record.path

def rowPaths (records : List MarkedPathRecord) : List (List Nat) := records.map MarkedPathRecord.path
def rowLengths (records : List MarkedPathRecord) : List Nat := records.map MarkedPathRecord.lengthValue
def rowMasses (records : List MarkedPathRecord) : List Nat := records.map MarkedPathRecord.massValue
def rowSizes (records : List MarkedPathRecord) : List Nat := records.map fun r => r.path.length
def rowSource (records : List MarkedPathRecord) : List Nat := (rowPaths records).flatten
def rowPrefixLengths (prices : List Nat) (target factor cutoff : Nat) (records : List MarkedPathRecord) : List Nat :=
  records.map fun r => (markedRecordPrefix prices target factor cutoff r).length

structure MarkedRowInput where
  prices : List Nat
  records : List MarkedPathRecord
  target : Nat
  factor : Nat
  cutoff : Nat
  oldPrefixes : List Nat

wram_def writeMarkedLengths (self scanner selector : Nat)
    (prices, sizes, source, lengths, masses, count, target, factor, cutoff, out) {
  if count == 0 { return 0 }
  size := mem[sizes]
  selected := selector(mem[lengths], mem[masses], target, cutoff)
  kept := scanner(prices, source, size, selected, factor)
  mem[out] := kept
  ignored := self(prices, sizes + 1, source + size, lengths + 1, masses + 1,
    count - 1, target, factor, cutoff, out + 1)
  return 0
}

def markedRowSpec (w : Nat) : Spec MarkedRowInput where
  pre := fun input args => ⨆ (p : Nat) (sizes : Nat) (source : Nat) (lengths : Nat) (masses : Nat) (out : Nat),
    ⌜args = [p, sizes, source, lengths, masses, input.records.length, input.target, input.factor, input.cutoff, out] ∧
      input.oldPrefixes.length = input.records.length ∧
      (∀ r ∈ input.records, ∀ v ∈ r.path, v < input.prices.length) ∧
      (∀ r ∈ input.records, pathIntegerCost input.prices r.path * input.factor < 2 ^ w) ∧
      sizes + input.records.length < 2 ^ w ∧ source + (rowSource input.records).length < 2 ^ w ∧
      lengths + input.records.length < 2 ^ w ∧ masses + input.records.length < 2 ^ w ∧
      out + input.records.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list p input.prices * Assn.list sizes (rowSizes input.records) * Assn.list source (rowSource input.records) *
      Assn.list lengths (rowLengths input.records) * Assn.list masses (rowMasses input.records) *
      Assn.list out input.oldPrefixes
  post := fun input args value => ⨆ (p : Nat) (sizes : Nat) (source : Nat) (lengths : Nat) (masses : Nat) (out : Nat),
    ⌜args = [p, sizes, source, lengths, masses, input.records.length, input.target, input.factor, input.cutoff, out] ∧
      value = 0⌝ *
      Assn.list p input.prices * Assn.list sizes (rowSizes input.records) * Assn.list source (rowSource input.records) *
      Assn.list lengths (rowLengths input.records) * Assn.list masses (rowMasses input.records) *
      Assn.list out (rowPrefixLengths input.prices input.target input.factor input.cutoff input.records)

def markedRowCost (input : MarkedRowInput) : Nat :=
  80 * (rowSource input.records).length + 360 * input.records.length + 60

theorem writeMarkedLengths_meets {w : Nat} {program : Program} {self scanner selector : Nat}
    (hp : program.procs[self]? = some (writeMarkedLengths self scanner selector))
    (hs : program.procs[scanner]? = some (scanMarkedPrefix scanner))
    (ht : program.procs[selector]? = some selectMarkedTarget) :
    Meets w program self ((markedRowSpec w).withCost fun input _ => markedRowCost input) := by
  have hscan := scanMarkedPrefix_meets (w := w) hs
  have hselect := selectMarkedTarget_meets (w := w) ht
  refine meets_of_below (fun input _ => input.records.length) hp fun N hN => ?_
  sep_enter ⟨prices, records, target, factor, cutoff, old⟩ with
    hsmall hlen hvalid hbounded hsizes hsource hlengths hmasses hout hcap
  cases records with
  | nil =>
    have ho : old = [] := by simpa using hlen
    subst old
    simp only [markedRowSpec, Spec.withCost, Spec.below, markedRowCost, rowPaths, rowLengths,
      rowMasses, rowSizes, rowSource, rowPrefixLengths, List.map_nil, List.flatten_nil,
      List.length_nil, Assn.list_nil]
    sep_run
  | cons record records =>
    cases old with
    | nil => simp at hlen
    | cons first rest =>
      have hr : rest.length = records.length := by simpa using hlen
      have hv : ∀ v ∈ record.path, v < prices.length := hvalid record (by simp)
      have hvs : ∀ r ∈ records, ∀ v ∈ r.path, v < prices.length := fun r hr => hvalid r (by simp [hr])
      have hb := hbounded record (by simp)
      have hbs : ∀ r ∈ records, pathIntegerCost prices r.path * factor < 2 ^ w :=
        fun r hr => hbounded r (by simp [hr])
      simp only [markedRowSpec, Spec.withCost, Spec.below, markedRowCost, rowPaths, rowLengths,
        rowMasses, rowSizes, rowSource, rowPrefixLengths, List.map_cons, List.flatten_cons,
        List.length_cons, List.length_append, Assn.list_cons, Assn.list_append, Nat.add_assoc]
      sep_step
      sep_step
      sep_step
      sep_step from (record.lengthValue, record.massValue, target, cutoff)
      have hselected : selected = retainedTarget record.lengthValue record.massValue target cutoff := by assumption
      subst selected
      sep_step from (prices, record.path, retainedTarget record.lengthValue record.massValue target cutoff, factor)
      sep_step
      sep_step from (⟨prices, records, target, factor, cutoff, rest⟩ : MarkedRowInput)
      sep_run
      all_goals try simp only [markedRowCost, rowSource, rowPaths, markedRecordPrefix,
        List.map_cons, List.flatten_cons, List.length_cons, List.length_append,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
      all_goals try sep_entail
      all_goals omega

def markedRowProgram : Program := ⟨[writeMarkedLengths 0 1 2, scanMarkedPrefix 1, selectMarkedTarget]⟩

theorem markedRowProgram_correct (w : Nat) :
    Meets w markedRowProgram 0 ((markedRowSpec w).withCost fun input _ => markedRowCost input) :=
  writeMarkedLengths_meets (scanner := 1) (selector := 2)
    (by simp [markedRowProgram]) (by simp [markedRowProgram]) (by simp [markedRowProgram])

theorem markedRowProgram_deterministic : markedRowProgram.IsDeterministic := by
  simp [markedRowProgram, Program.IsDeterministic, writeMarkedLengths, scanMarkedPrefix,
    selectMarkedTarget, Stmt.NoRand]

/-- The retention condition in the row producer is the actual quantile output
condition, and its nonzero descriptors name precisely the marked source prefixes. -/
theorem markedRecordPrefix_paper (prices lengths masses : List Fraction) (threshold : Fraction)
    (position index : Nat) (path : List Nat) (hi : index < lengths.length)
    (hvalid : ∀ v ∈ path, v < prices.length) :
    markedRecordPrefix (scaledList prices) (threshold.numerator * commonDenominator prices)
      threshold.denominator (quantileCutKey lengths position)
      ⟨path, (scaledList lengths).getD index 0, (scaledList masses).getD index 0⟩ =
      if index ∈ quantileRetainedIDs lengths masses position then
        BuyAtBulkTight.Packing.thresholdPrefix (fun v => ((prices.getD v default).value : ℝ))
          (threshold.value : ℝ) path
      else [] := by
  have he : index ∈ quantileRetainedIDs lengths masses position ↔
      0 < (scaledList masses).getD index 0 ∧
        (scaledList lengths).getD index 0 ≤ quantileCutKey lengths position := by
    simp only [quantileRetainedIDs, retainedRecordIDs_mem, recordOrder_mem, hi, true_and]
  by_cases hm : index ∈ quantileRetainedIDs lengths masses position
  · have hh := he.mp hm
    simp only [markedRecordPrefix, retainedTarget, hh, ite_true, hm]
    exact rationalMarkedPrefix_paper prices threshold path hvalid
  · have hh := mt he.mpr hm
    simp only [markedRecordPrefix, retainedTarget, hh, ite_false, hm, integerThresholdPrefix_zero]

end BuyAtBulkTight.Execution.ExactRational
