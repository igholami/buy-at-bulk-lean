import BuyAtBulkTight.Execution.RationalRecordSortMachine
import BuyAtBulkTight.Execution.RationalQuantileWords
import BuyAtBulkTight.Execution.RetainedIDsMachine

/-!
# Closed rational quantile selection and retained-path ID production

The fifteen procedures sort the supplied lengths, normalize the supplied flow
masses, gather and scan them in that same order, search the exact retention
target, read the chosen original ID, and write every positive-flow record at or
below its length. Unit flow and the supplied retention fraction imply the search
is successful. No quantile or retained-ID answer is an input premise.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep BuyAtBulkTight.Execution.OccurrenceKeys

def quantileCutID (lengths : List Fraction) (position : Nat) : Nat :=
  (recordOrder lengths).getD position 0

def quantileCutKey (lengths : List Fraction) (position : Nat) : Nat :=
  (scaledList lengths).getD (quantileCutID lengths position) 0

def quantileRetainedIDs (lengths masses : List Fraction) (position : Nat) : List Nat :=
  retainedRecordIDs (scaledList lengths) (scaledList masses) (recordOrder lengths)
    (quantileCutKey lengths position)

structure RationalQuantileInput where
  lengths : List Fraction
  masses : List Fraction
  retention : Fraction
  oldLengths : List Nat
  oldKeys : List Nat
  oldSortTemporary : List Nat
  oldOrder : List Nat
  oldMasses : List Nat
  oldPrefixes : List Nat
  oldRetained : List Nat
  oldCutID : Nat

def RationalQuantileInput.sortInput (input : RationalQuantileInput) : RationalSortInput :=
  ⟨input.lengths, input.oldLengths, input.oldKeys, input.oldSortTemporary, input.oldOrder⟩

wram_def selectRationalQuantile (sorter product scaler massSearch retainer : Nat)
    (ln, ld, mn, md, count, rn, rd, lengthValues, keys, sortTemporary, order, massValues, prefixes, retained, cutOut) {
  ignored := sorter(ln, ld, count, lengthValues, keys, sortTemporary, order)
  common := product(md, count)
  ignored := scaler(mn, md, count, common, massValues)
  position := massSearch(massValues, order, count, rd, rn * common, prefixes)
  cutID := mem[order + position]
  cutoff := mem[lengthValues + cutID]
  mem[cutOut] := cutID
  kept := retainer(lengthValues, massValues, order, count, cutoff, retained)
  return kept
}

def rationalQuantileSpec (w : Nat) : Spec RationalQuantileInput where
  pre := fun input args =>
    ⨆ (ln : Nat) (ld : Nat) (mn : Nat) (md : Nat) (lengthValues : Nat) (keys : Nat)
      (sortTemporary : Nat) (order : Nat) (massValues : Nat) (prefixes : Nat) (retained : Nat) (cutOut : Nat),
    ⌜args = [ln, ld, mn, md, input.lengths.length, input.retention.numerator, input.retention.denominator,
        lengthValues, keys, sortTemporary, order, massValues, prefixes, retained, cutOut] ∧
      input.masses.length = input.lengths.length ∧ (input.masses.map Fraction.value).sum = 1 ∧
      0 < input.retention.value ∧ input.retention.value ≤ 1 ∧
      input.oldLengths.length = input.lengths.length ∧ input.oldKeys.length = input.lengths.length ∧
      input.oldSortTemporary.length = input.lengths.length ∧ input.oldOrder.length = input.lengths.length ∧
      input.oldMasses.length = input.lengths.length ∧ input.oldPrefixes.length = input.lengths.length ∧
      input.oldRetained.length = input.lengths.length ∧
      quantileWordSize input.lengths input.masses input.retention ≤ w⌝ *
      Assn.list ln (numerators input.lengths) * Assn.list ld (denominators input.lengths) *
      Assn.list mn (numerators input.masses) * Assn.list md (denominators input.masses) *
      Assn.list lengthValues input.oldLengths * Assn.list keys input.oldKeys *
      Assn.list sortTemporary input.oldSortTemporary * Assn.list order input.oldOrder *
      Assn.list massValues input.oldMasses * Assn.list prefixes input.oldPrefixes *
      Assn.list retained input.oldRetained * (cutOut ↦ input.oldCutID)
  post := fun input args kept =>
    ⨆ (ln : Nat) (ld : Nat) (mn : Nat) (md : Nat) (lengthValues : Nat) (keys : Nat)
      (sortTemporary : Nat) (order : Nat) (massValues : Nat) (prefixes : Nat) (retained : Nat) (cutOut : Nat)
      (position : Nat) (scratch : List Nat),
    ⌜args = [ln, ld, mn, md, input.lengths.length, input.retention.numerator, input.retention.denominator,
        lengthValues, keys, sortTemporary, order, massValues, prefixes, retained, cutOut] ∧
      FirstMassIndex (gatheredValues (scaledList input.masses) (recordOrder input.lengths) input.retention.denominator)
        (rationalMassTarget input.masses input.retention) position ∧
      input.masses.length = input.lengths.length ∧
      kept = (quantileRetainedIDs input.lengths input.masses position).length ∧
      scratch.length = input.lengths.length⌝ *
      Assn.list ln (numerators input.lengths) * Assn.list ld (denominators input.lengths) *
      Assn.list mn (numerators input.masses) * Assn.list md (denominators input.masses) *
      Assn.list lengthValues (scaledList input.lengths) * Assn.list keys (recordKeys input.lengths) *
      Assn.list sortTemporary scratch * Assn.list order (recordOrder input.lengths) *
      Assn.list massValues (scaledList input.masses) *
      Assn.list prefixes (WordRAM.Std.prefixSumList
        (gatheredValues (scaledList input.masses) (recordOrder input.lengths) input.retention.denominator)) *
      Assn.list retained (quantileRetainedIDs input.lengths input.masses position ++ input.oldRetained.drop kept) *
      (cutOut ↦ quantileCutID input.lengths position)

def rationalQuantileCost (n : Nat) : Nat :=
  rationalRecordSortCost n + 222 * n + 24 * Nat.clog 2 (n + 1) + 500

set_option maxHeartbeats 1800000 in
theorem selectRationalQuantile_meets {w : Nat} {program : Program}
    {proc sorter product scaler massSearch retainer : Nat}
    (hp : program.procs[proc]? = some (selectRationalQuantile sorter product scaler massSearch retainer))
    (hsort : Meets w program sorter ((rationalRecordSortSpec w).withCost
      fun input _ => rationalRecordSortCost input.records.length))
    (hproduct : program.procs[product]? = some multiplyDenominators)
    (hscaler : program.procs[scaler]? = some scaleRationals)
    (hsearch : Meets w program massSearch ((orderedMassSearchSpec w).withCost
      fun input _ => orderedMassSearchCost input.2.1.length))
    (hretainer : program.procs[retainer]? = some writeRetainedIDs) :
    Meets w program proc ((rationalQuantileSpec w).withCost fun input _ => rationalQuantileCost input.lengths.length) := by
  have hprod := multiplyDenominators_meets (w := w) hproduct
  have hscale := scaleRationals_meets (w := w) hscaler
  have hretain := writeRetainedIDs_meets (w := w) hretainer
  sep_enter input with hlen hunit hpos hone hL hK hT hO hM hP hR hwidth
  have hcapMono : 2 ^ quantileWordSize input.lengths input.masses input.retention ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) hwidth
  have hlengthWidth := (lengthSortWordSize_le_quantile input.lengths input.masses input.retention).trans hwidth
  have hmassWidth := (massSortWordSize_le_quantile input.lengths input.masses input.retention hlen).trans hwidth
  have hmassCap := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hmassWidth
  have hmassFit := rational_records_fit input.masses
  have hcommon := hmassFit.1.trans_le hmassCap
  have hscaled : ∀ q ∈ input.masses, scaled input.masses q < 2 ^ w :=
    fun q hq => (hmassFit.2.1 q hq).trans_le hmassCap
  have htotalEq := ordered_rational_mass_total input.lengths input.masses input.retention hlen hunit
  have htotal : (gatheredValues (scaledList input.masses) (recordOrder input.lengths) input.retention.denominator).sum < 2 ^ w := by
    rw [htotalEq]
    exact (rationalMassTotal_fits input.lengths input.masses input.retention).trans_le hcapMono
  have htarget := rationalMassTarget_positive input.masses input.retention hpos
  have hfull := rationalMassTarget_le_total input.lengths input.masses input.retention hlen hunit hone
  have htargetRoom := (rationalMassTarget_fits input.lengths input.masses input.retention).trans_le hcapMono
  have hroom := (quantile_address_capacity input.lengths input.masses input.retention).trans_le hcapMono
  have hcap : 2 < 2 ^ w := by omega
  have hordLen : (recordOrder input.lengths).length = input.lengths.length := (recordOrder_perm input.lengths).length_eq.trans (by simp)
  have hdenLen : (denominators input.masses).length = input.lengths.length := by simp [denominators, hlen]
  have hscaleLen : (scaledList input.masses).length = input.lengths.length := by simp [hlen]
  have hpositive : ∀ d ∈ denominators input.masses, 0 < d := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact q.positive
  have hvalid : ∀ i ∈ recordOrder input.lengths, i < (scaledList input.masses).length := by
    intro i hi
    simpa only [scaledList_length, hlen] using recordOrder_mem.mp hi
  have hvalidBoth : ∀ i ∈ recordOrder input.lengths,
      i < (scaledList input.lengths).length ∧ i < (scaledList input.masses).length := by
    intro i hi
    exact ⟨by simpa using recordOrder_mem.mp hi, hvalid i hi⟩
  sep_step from (input.sortInput)
  simp only [RationalQuantileInput.sortInput] at *
  sep_step from (denominators input.masses)
  have hcommonEq : common = commonDenominator input.masses := by assumption
  subst common
  sep_step from (input.masses, input.oldMasses)
  sep_step from (scaledList input.masses, recordOrder input.lengths, input.retention.denominator,
    rationalMassTarget input.masses input.retention, input.oldPrefixes)
  have hfirst := ‹FirstMassIndex
    (gatheredValues (scaledList input.masses) (recordOrder input.lengths) input.retention.denominator)
    (rationalMassTarget input.masses input.retention) position›
  have hposition : position < (recordOrder input.lengths).length := by simpa using hfirst.valid
  have hid : (recordOrder input.lengths)[position] < (scaledList input.lengths).length := by
    simpa using recordOrder_mem.mp (List.getElem_mem hposition)
  have hcutID : quantileCutID input.lengths position = (recordOrder input.lengths)[position] :=
    List.getD_eq_getElem (recordOrder input.lengths) 0 hposition
  have hcutKey : quantileCutKey input.lengths position =
      (scaledList input.lengths)[(recordOrder input.lengths)[position]] := by
    unfold quantileCutKey
    rw [hcutID]
    exact List.getD_eq_getElem (scaledList input.lengths) 0 hid
  sep_step
  have hreadID : cutID = (recordOrder input.lengths)[position] := by assumption
  subst cutID
  sep_step
  have hreadKey : cutoff = (scaledList input.lengths)[(recordOrder input.lengths)[position]] := by assumption
  subst cutoff
  sep_step
  sep_step from (scaledList input.lengths, scaledList input.masses, recordOrder input.lengths,
    quantileCutKey input.lengths position, input.oldRetained)
  sep_run
  all_goals try
    refine le_trans ?_ (Assn.mul_le_mul_of_le (by
      apply Assn.le_iSup_of ln
      apply Assn.le_iSup_of ld
      apply Assn.le_iSup_of mn
      apply Assn.le_iSup_of md
      apply Assn.le_iSup_of lengthValues
      apply Assn.le_iSup_of keys
      apply Assn.le_iSup_of sortTemporary
      apply Assn.le_iSup_of order
      apply Assn.le_iSup_of massValues
      apply Assn.le_iSup_of prefixes
      apply Assn.le_iSup_of retained
      apply Assn.le_iSup_of cutOut
      apply Assn.le_iSup_of position
      apply Assn.le_iSup_of scratch
      exact le_rfl) le_rfl)
  all_goals try simp only [commonDenominator, rationalMassTarget, quantileRetainedIDs,
    hcutID, hcutKey, rationalQuantileCost, orderedMassSearchCost,
    hordLen, hlen, scaledList_length, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  all_goals try sep_entail
  all_goals omega

def rationalQuantileProgram : Program :=
  ⟨[selectRationalQuantile 1 2 3 10 14,
    sortRationalRecords 2 3 4 9, multiplyDenominators, scaleRationals,
    sortOccurrences 5 6, encodeKeys, WordRAM.Std.msort 7 8 6, WordRAM.Std.merge, WordRAM.Std.copy,
    decodeRecordKeys, orderedMassSearch 11 12 13, gatherMasses, WordRAM.Std.prefixSums,
    WordRAM.Std.lowerBound, writeRetainedIDs]⟩

theorem rationalQuantileProgram_correct (w : Nat) :
    Meets w rationalQuantileProgram 0
      ((rationalQuantileSpec w).withCost fun input _ => rationalQuantileCost input.lengths.length) := by
  have hm : Meets w rationalQuantileProgram 7 ((WordRAM.Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (WordRAM.Std.merge_meets (w := w) (p := rationalQuantileProgram) (f := 7)
      (by simp [rationalQuantileProgram])).withCost_mono (fun x args => by omega)
  have hc : Meets w rationalQuantileProgram 8 ((WordRAM.Std.copySpec w).withCost
      fun x _ => 17 * (x.1.length + 1)) :=
    (WordRAM.Std.copy_meets (w := w) (p := rationalQuantileProgram) (f := 8)
      (by simp [rationalQuantileProgram])).withCost_mono (fun x args => by omega)
  have hs := WordRAM.Std.msort_meets (w := w) (p := rationalQuantileProgram) (f := 6)
    (mg := 7) (cp := 8) (Km := 43) (Kc := 17) (by simp [rationalQuantileProgram]) hm hc
  have hi := sortOccurrences_meets (w := w) (program := rationalQuantileProgram) (proc := 4)
    (encoder := 5) (sorter := 6) (by simp [rationalQuantileProgram]) (by simp [rationalQuantileProgram]) hs
  have hsort := sortRationalRecords_meets (w := w) (program := rationalQuantileProgram) (proc := 1)
    (product := 2) (scaler := 3) (indexer := 4) (decoder := 9)
    (by simp [rationalQuantileProgram]) (by simp [rationalQuantileProgram])
    (by simp [rationalQuantileProgram]) hi (by simp [rationalQuantileProgram])
  have hsearch := orderedMassSearch_meets (w := w) (program := rationalQuantileProgram) (proc := 10)
    (gather := 11) (summer := 12) (search := 13)
    (by simp [rationalQuantileProgram]) (by simp [rationalQuantileProgram])
    (by simp [rationalQuantileProgram]) (by simp [rationalQuantileProgram])
  exact selectRationalQuantile_meets (sorter := 1) (product := 2) (scaler := 3) (massSearch := 10) (retainer := 14)
    (by simp [rationalQuantileProgram]) hsort (by simp [rationalQuantileProgram])
    (by simp [rationalQuantileProgram]) hsearch (by simp [rationalQuantileProgram])

theorem rationalQuantileProgram_deterministic : rationalQuantileProgram.IsDeterministic := by
  simp [rationalQuantileProgram, Program.IsDeterministic, selectRationalQuantile,
    sortRationalRecords, multiplyDenominators, scaleRationals, sortOccurrences, encodeKeys,
    WordRAM.Std.msort, WordRAM.Std.merge, WordRAM.Std.copy, decodeRecordKeys, orderedMassSearch,
    gatherMasses, WordRAM.Std.prefixSums, WordRAM.Std.lowerBound, writeRetainedIDs, forRange, forUp, Stmt.NoRand]

theorem rationalQuantileCost_le (n : Nat) :
    rationalQuantileCost n ≤ 1500 * (n * Nat.clog 2 n + n + 1) := by
  have hs := rationalRecordSortCost_le n
  have hc : Nat.clog 2 (n + 1) ≤ n + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  unfold rationalQuantileCost
  omega

end BuyAtBulkTight.Execution.ExactRational
