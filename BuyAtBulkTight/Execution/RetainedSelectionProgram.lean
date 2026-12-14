import BuyAtBulkTight.Execution.RationalRetentionBridge

/-!
# Closed quantile, retention, and cheapest-path selection

The caller executes the quantile program, normalizes buying costs, scans the
actual retained prefix, stores its count, and returns its cheapest original ID.
Every subprocedure is present in the seventeen-procedure program. The cost is
the exact proved sorting bound plus linear scans; no minimum answer is supplied.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep BuyAtBulkTight.Execution.OccurrenceKeys

structure RetainedSelectionInput extends RationalQuantileInput where
  buying : List Fraction
  oldBuying : List Nat
  oldKept : Nat

def selectionWordSize (lengths masses buying : List Fraction) (retention : Fraction) : Nat :=
  quantileWordSize lengths masses retention + inputBits buying + 16

theorem quantileWidth_le_selection (lengths masses buying : List Fraction) (retention : Fraction) :
    quantileWordSize lengths masses retention ≤ selectionWordSize lengths masses buying retention := by
  unfold selectionWordSize
  omega

theorem buyingWidth_le_selection (lengths masses buying : List Fraction) (retention : Fraction)
    (hlen : buying.length = lengths.length) :
    rationalSortWordSize buying ≤ selectionWordSize lengths masses buying retention := by
  unfold selectionWordSize quantileWordSize rationalSortWordSize
  omega

theorem selectionWordSize_le_inputBits (lengths masses buying : List Fraction) (retention : Fraction) :
    selectionWordSize lengths masses buying retention ≤
      2 * (quantileInputBits lengths masses retention + inputBits buying) + 32 := by
  have hq := quantileWordSize_le_inputBits lengths masses retention
  unfold selectionWordSize
  omega

wram_def selectRetainedCheapest (quantiler product scaler minimum : Nat)
    (ln, ld, mn, md, count, rn, rd, lengthValues, keys, sortTemporary, order, massValues, prefixes,
      retained, cutOut, bn, bd, buyingValues, keptOut) {
  kept := quantiler(ln, ld, mn, md, count, rn, rd, lengthValues, keys, sortTemporary, order,
    massValues, prefixes, retained, cutOut)
  common := product(bd, count)
  ignored := scaler(bn, bd, count, common, buyingValues)
  chosen := minimum(buyingValues, retained, kept)
  mem[keptOut] := kept
  return chosen
}

def retainedSelectionSpec (w : Nat) : Spec RetainedSelectionInput where
  pre := fun input args =>
    ⨆ (ln : Nat) (ld : Nat) (mn : Nat) (md : Nat) (lengthValues : Nat) (keys : Nat)
      (sortTemporary : Nat) (order : Nat) (massValues : Nat) (prefixes : Nat) (retained : Nat)
      (cutOut : Nat) (bn : Nat) (bd : Nat) (buyingValues : Nat) (keptOut : Nat),
    ⌜args = [ln, ld, mn, md, input.lengths.length, input.retention.numerator, input.retention.denominator,
        lengthValues, keys, sortTemporary, order, massValues, prefixes, retained, cutOut,
        bn, bd, buyingValues, keptOut] ∧
      input.masses.length = input.lengths.length ∧ input.buying.length = input.lengths.length ∧
      (input.masses.map Fraction.value).sum = 1 ∧ 0 < input.retention.value ∧ input.retention.value ≤ 1 ∧
      input.oldLengths.length = input.lengths.length ∧ input.oldKeys.length = input.lengths.length ∧
      input.oldSortTemporary.length = input.lengths.length ∧ input.oldOrder.length = input.lengths.length ∧
      input.oldMasses.length = input.lengths.length ∧ input.oldPrefixes.length = input.lengths.length ∧
      input.oldRetained.length = input.lengths.length ∧ input.oldBuying.length = input.lengths.length ∧
      selectionWordSize input.lengths input.masses input.buying input.retention ≤ w⌝ *
      Assn.list ln (numerators input.lengths) * Assn.list ld (denominators input.lengths) *
      Assn.list mn (numerators input.masses) * Assn.list md (denominators input.masses) *
      Assn.list lengthValues input.oldLengths * Assn.list keys input.oldKeys *
      Assn.list sortTemporary input.oldSortTemporary * Assn.list order input.oldOrder *
      Assn.list massValues input.oldMasses * Assn.list prefixes input.oldPrefixes *
      Assn.list retained input.oldRetained * (cutOut ↦ input.oldCutID) *
      Assn.list bn (numerators input.buying) * Assn.list bd (denominators input.buying) *
      Assn.list buyingValues input.oldBuying * (keptOut ↦ input.oldKept)
  post := fun input args chosen =>
    ⨆ (ln : Nat) (ld : Nat) (mn : Nat) (md : Nat) (lengthValues : Nat) (keys : Nat)
      (sortTemporary : Nat) (order : Nat) (massValues : Nat) (prefixes : Nat) (retained : Nat)
      (cutOut : Nat) (bn : Nat) (bd : Nat) (buyingValues : Nat) (keptOut : Nat)
      (position : Nat) (scratch : List Nat),
    ⌜args = [ln, ld, mn, md, input.lengths.length, input.retention.numerator, input.retention.denominator,
        lengthValues, keys, sortTemporary, order, massValues, prefixes, retained, cutOut,
        bn, bd, buyingValues, keptOut] ∧
      FirstMassIndex (gatheredValues (scaledList input.masses) (recordOrder input.lengths) input.retention.denominator)
        (rationalMassTarget input.masses input.retention) position ∧
      input.masses.length = input.lengths.length ∧ input.buying.length = input.lengths.length ∧
      0 < input.retention.value ∧ chosen ∈ quantileRetainedIDs input.lengths input.masses position ∧
      (∀ j ∈ quantileRetainedIDs input.lengths input.masses position,
        (scaledList input.buying).getD chosen 0 ≤ (scaledList input.buying).getD j 0) ∧
      scratch.length = input.lengths.length⌝ *
      Assn.list ln (numerators input.lengths) * Assn.list ld (denominators input.lengths) *
      Assn.list mn (numerators input.masses) * Assn.list md (denominators input.masses) *
      Assn.list lengthValues (scaledList input.lengths) * Assn.list keys (recordKeys input.lengths) *
      Assn.list sortTemporary scratch * Assn.list order (recordOrder input.lengths) *
      Assn.list massValues (scaledList input.masses) *
      Assn.list prefixes (WordRAM.Std.prefixSumList
        (gatheredValues (scaledList input.masses) (recordOrder input.lengths) input.retention.denominator)) *
      Assn.list retained (quantileRetainedIDs input.lengths input.masses position ++
        input.oldRetained.drop (quantileRetainedIDs input.lengths input.masses position).length) *
      (cutOut ↦ quantileCutID input.lengths position) *
      Assn.list bn (numerators input.buying) * Assn.list bd (denominators input.buying) *
      Assn.list buyingValues (scaledList input.buying) *
      (keptOut ↦ (quantileRetainedIDs input.lengths input.masses position).length)

def retainedSelectionCost (n : Nat) : Nat := rationalQuantileCost n + 130 * n + 300

set_option maxHeartbeats 2400000 in
theorem selectRetainedCheapest_meets {w : Nat} {program : Program}
    {proc quantiler product scaler minimum : Nat}
    (hp : program.procs[proc]? = some (selectRetainedCheapest quantiler product scaler minimum))
    (hq : Meets w program quantiler ((rationalQuantileSpec w).withCost
      fun input _ => rationalQuantileCost input.lengths.length))
    (hd : program.procs[product]? = some multiplyDenominators)
    (hs : program.procs[scaler]? = some scaleRationals)
    (hm : program.procs[minimum]? = some minimumRetainedID) :
    Meets w program proc ((retainedSelectionSpec w).withCost
      fun input _ => retainedSelectionCost input.lengths.length) := by
  have hproduct := multiplyDenominators_meets (w := w) hd
  have hscale := scaleRationals_meets (w := w) hs
  have hminimum := minimumRetainedID_meets (w := w) hm
  sep_enter input with hmassLen hbuyLen hunit hpos hone hL hK hT hO hM hP hR hB hwidth
  have hquantileWidth := (quantileWidth_le_selection input.lengths input.masses input.buying input.retention).trans hwidth
  have hbuyWidth := (buyingWidth_le_selection input.lengths input.masses input.buying input.retention hbuyLen).trans hwidth
  have hbuyCap := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hbuyWidth
  have hfit := rational_records_fit input.buying
  have hcommon := hfit.1.trans_le hbuyCap
  have hscaled : ∀ q ∈ input.buying, scaled input.buying q < 2 ^ w :=
    fun q hq => (hfit.2.1 q hq).trans_le hbuyCap
  have haddress := (rational_address_capacity input.buying).trans_le hbuyCap
  have hcap : 2 < 2 ^ w := by omega
  have hdenLen : (denominators input.buying).length = input.lengths.length := by
    simp only [denominators, List.length_map, hbuyLen]
  have hdenPositive : ∀ d ∈ denominators input.buying, 0 < d := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact q.positive
  sep_step from (input.toRationalQuantileInput)
  have hfirst := ‹FirstMassIndex
    (gatheredValues (scaledList input.masses) (recordOrder input.lengths) input.retention.denominator)
    (rationalMassTarget input.masses input.retention) position›
  have hkept : kept = (quantileRetainedIDs input.lengths input.masses position).length := by assumption
  subst kept
  have hnonempty := quantileRetainedIDs_nonempty hmassLen hpos hfirst
  have hvalid : ∀ j ∈ quantileRetainedIDs input.lengths input.masses position,
      j < (scaledList input.buying).length := by
    intro j hj
    simpa only [scaledList_length, hbuyLen] using
      ((quantileRetainedIDs_exact hmassLen hfirst j).mp hj).1
  have hkeptBound : (quantileRetainedIDs input.lengths input.masses position).length ≤ input.lengths.length := by
    exact (retainedRecordIDs_length_le _ _ _ _).trans_eq
      ((recordOrder_perm input.lengths).length_eq.trans (by simp))
  sep_step from (denominators input.buying)
  have he : common = commonDenominator input.buying := by assumption
  subst common
  sep_step from (input.buying, input.oldBuying)
  simp only [Assn.list_append]
  sep_step from (scaledList input.buying, quantileRetainedIDs input.lengths input.masses position)
  simp only [retainedSelectionSpec, Spec.withCost, Assn.list_append]
  sep_run
  all_goals try simp only [commonDenominator, retainedSelectionCost, hdenLen, hbuyLen,
    scaledList_length, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  all_goals omega

def retainedSelectionProgram : Program :=
  ⟨[selectRetainedCheapest 1 3 4 16, selectRationalQuantile 2 3 4 11 15,
    sortRationalRecords 3 4 5 10, multiplyDenominators, scaleRationals,
    sortOccurrences 6 7, encodeKeys, WordRAM.Std.msort 8 9 7, WordRAM.Std.merge, WordRAM.Std.copy,
    decodeRecordKeys, orderedMassSearch 12 13 14, gatherMasses, WordRAM.Std.prefixSums,
    WordRAM.Std.lowerBound, writeRetainedIDs, minimumRetainedID]⟩

theorem retainedSelectionProgram_correct (w : Nat) :
    Meets w retainedSelectionProgram 0
      ((retainedSelectionSpec w).withCost fun input _ => retainedSelectionCost input.lengths.length) := by
  have hm : Meets w retainedSelectionProgram 8 ((WordRAM.Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (WordRAM.Std.merge_meets (w := w) (p := retainedSelectionProgram) (f := 8)
      (by simp [retainedSelectionProgram])).withCost_mono (fun x args => by omega)
  have hc : Meets w retainedSelectionProgram 9 ((WordRAM.Std.copySpec w).withCost
      fun x _ => 17 * (x.1.length + 1)) :=
    (WordRAM.Std.copy_meets (w := w) (p := retainedSelectionProgram) (f := 9)
      (by simp [retainedSelectionProgram])).withCost_mono (fun x args => by omega)
  have hs := WordRAM.Std.msort_meets (w := w) (p := retainedSelectionProgram) (f := 7)
    (mg := 8) (cp := 9) (Km := 43) (Kc := 17) (by simp [retainedSelectionProgram]) hm hc
  have hi := sortOccurrences_meets (w := w) (program := retainedSelectionProgram) (proc := 5)
    (encoder := 6) (sorter := 7) (by simp [retainedSelectionProgram]) (by simp [retainedSelectionProgram]) hs
  have hsort := sortRationalRecords_meets (w := w) (program := retainedSelectionProgram) (proc := 2)
    (product := 3) (scaler := 4) (indexer := 5) (decoder := 10)
    (by simp [retainedSelectionProgram]) (by simp [retainedSelectionProgram])
    (by simp [retainedSelectionProgram]) hi (by simp [retainedSelectionProgram])
  have hsearch := orderedMassSearch_meets (w := w) (program := retainedSelectionProgram) (proc := 11)
    (gather := 12) (summer := 13) (search := 14)
    (by simp [retainedSelectionProgram]) (by simp [retainedSelectionProgram])
    (by simp [retainedSelectionProgram]) (by simp [retainedSelectionProgram])
  have hquantile := selectRationalQuantile_meets (program := retainedSelectionProgram) (proc := 1)
    (sorter := 2) (product := 3) (scaler := 4) (massSearch := 11) (retainer := 15)
    (by simp [retainedSelectionProgram]) hsort (by simp [retainedSelectionProgram])
    (by simp [retainedSelectionProgram]) hsearch (by simp [retainedSelectionProgram])
  exact selectRetainedCheapest_meets (quantiler := 1) (product := 3) (scaler := 4) (minimum := 16)
    (by simp [retainedSelectionProgram]) hquantile (by simp [retainedSelectionProgram])
    (by simp [retainedSelectionProgram]) (by simp [retainedSelectionProgram])

theorem retainedSelectionProgram_deterministic : retainedSelectionProgram.IsDeterministic := by
  simp [retainedSelectionProgram, Program.IsDeterministic, selectRetainedCheapest,
    selectRationalQuantile, sortRationalRecords, multiplyDenominators, scaleRationals,
    sortOccurrences, encodeKeys, WordRAM.Std.msort, WordRAM.Std.merge, WordRAM.Std.copy,
    decodeRecordKeys, orderedMassSearch, gatherMasses, WordRAM.Std.prefixSums,
    WordRAM.Std.lowerBound, writeRetainedIDs, minimumRetainedID, forRange, forUp, Stmt.NoRand]

theorem retainedSelectionCost_le (n : Nat) :
    retainedSelectionCost n ≤ 1800 * (n * Nat.clog 2 n + n + 1) := by
  have hq := rationalQuantileCost_le n
  unfold retainedSelectionCost
  omega

end BuyAtBulkTight.Execution.ExactRational
