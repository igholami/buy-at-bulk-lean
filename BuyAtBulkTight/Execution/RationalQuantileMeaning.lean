import BuyAtBulkTight.Execution.RationalQuantileProgram
import BuyAtBulkTight.Rounding.FiniteQuantile
import Mathlib.Data.Rat.BigOperators

/-!
# The quantile program's stored IDs have the paper's exact meaning

The cutoff comes from the original record ID actually read by the program.
Its lower-tail conditions are exported in the same real-valued finite-quantile
predicate used by the rounding proof, and its output ID set is exactly that
predicate's positive-flow retained set. This does not account for producing the
initial path-cost arrays or for the subsequent center and packet algorithms.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open scoped BigOperators

def quantileCutoff (lengths : List Fraction) (position : Nat) : ℚ :=
  (lengths.getD (quantileCutID lengths position) default).value

theorem quantileCutID_valid {lengths masses : List Fraction} {retention : Fraction} {position : Nat}
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) :
    quantileCutID lengths position < lengths.length := by
  have hp : position < (recordOrder lengths).length := by simpa using hfirst.valid
  rw [quantileCutID, List.getD_eq_getElem (recordOrder lengths) 0 hp]
  exact recordOrder_mem.mp (List.getElem_mem hp)

theorem scaled_getD_positive {qs : List Fraction} {i : Nat} (hi : i < qs.length) :
    0 < (scaledList qs).getD i 0 ↔ 0 < (qs.getD i default).value := by
  have hD : (0 : ℚ) < commonDenominator qs := by exact_mod_cast commonDenominator_pos qs
  rw [← Nat.cast_pos (α := ℚ), scaled_getD_cast hi]
  exact mul_pos_iff_of_pos_left hD

theorem scaled_getD_order {qs : List Fraction} {i j : Nat} (hi : i < qs.length) (hj : j < qs.length) :
    (scaledList qs).getD i 0 ≤ (scaledList qs).getD j 0 ↔
      (qs.getD i default).value ≤ (qs.getD j default).value := by
  have hD : (0 : ℚ) < commonDenominator qs := by exact_mod_cast commonDenominator_pos qs
  rw [← Nat.cast_le (α := ℚ), scaled_getD_cast hi, scaled_getD_cast hj]
  exact mul_le_mul_iff_right₀ hD

theorem quantileRetainedIDs_exact {lengths masses : List Fraction} {retention : Fraction} {position : Nat}
    (hlen : masses.length = lengths.length)
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) (i : Nat) :
    i ∈ quantileRetainedIDs lengths masses position ↔
      i < lengths.length ∧ 0 < (masses.getD i default).value ∧
        (lengths.getD i default).value ≤ quantileCutoff lengths position := by
  rw [quantileRetainedIDs, retainedRecordIDs_mem, recordOrder_mem]
  by_cases hi : i < lengths.length
  · simp only [hi, true_and]
    rw [scaled_getD_positive (by omega), quantileCutKey,
      scaled_getD_order hi (quantileCutID_valid hfirst)]
    rfl
  · simp only [hi, false_and]

theorem quantileRetainedIDs_nodup (lengths masses : List Fraction) (position : Nat) :
    (quantileRetainedIDs lengths masses position).Nodup :=
  retainedRecordIDs_nodup _ _ _ _ (recordOrder_nodup lengths)

theorem quantileCutoff_rational {lengths masses : List Fraction} {retention : Fraction} {position : Nat}
    (hlen : masses.length = lengths.length)
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) :
    RationalListQuantile (recordOrder lengths) masses lengths retention (quantileCutoff lengths position) := by
  have hp : position < (recordOrder lengths).length := by simpa using hfirst.valid
  simpa only [quantileCutoff, quantileCutID, List.getD_eq_getElem (recordOrder lengths) 0 hp] using
    searched_rational_quantile lengths masses retention hlen hfirst

theorem quantileCutoff_real {lengths masses : List Fraction} {retention : Fraction} {position : Nat}
    (hlen : masses.length = lengths.length)
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) :
    BuyAtBulkTight.Rounding.IsFiniteQuantile (Finset.range lengths.length)
      (fun i => ((masses.getD i default).value : ℝ))
      (fun i => ((lengths.getD i default).value : ℝ))
      (retention.value : ℝ) (quantileCutoff lengths position : ℝ) := by
  classical
  have hq := quantileCutoff_rational hlen hfirst
  have hle : ((recordOrder lengths).filter fun i =>
      (lengths.getD i default).value ≤ quantileCutoff lengths position).toFinset =
      (Finset.range lengths.length).filter fun i =>
        ((lengths.getD i default).value : ℝ) ≤ (quantileCutoff lengths position : ℝ) := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, recordOrder_mem,
      Finset.mem_filter, Finset.mem_range, Rat.cast_le]
  have hlt : ((recordOrder lengths).filter fun i =>
      (lengths.getD i default).value < quantileCutoff lengths position).toFinset =
      (Finset.range lengths.length).filter fun i =>
        ((lengths.getD i default).value : ℝ) < (quantileCutoff lengths position : ℝ) := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, recordOrder_mem,
      Finset.mem_filter, Finset.mem_range, Rat.cast_lt]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi, he⟩ := hq.attained
    exact ⟨i, Finset.mem_range.mpr (recordOrder_mem.mp hi), by exact_mod_cast he⟩
  · have hh : (retention.value : ℝ) ≤
        (((((recordOrder lengths).filter fun i =>
          (lengths.getD i default).value ≤ quantileCutoff lengths position).map
            fun i => (masses.getD i default).value).sum : ℚ) : ℝ) := by exact_mod_cast hq.mass_ge
    rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ ((recordOrder_nodup lengths).filter _), hle] at hh
    exact hh
  · have hh : (((((recordOrder lengths).filter fun i =>
          (lengths.getD i default).value < quantileCutoff lengths position).map
            fun i => (masses.getD i default).value).sum : ℚ) : ℝ) < (retention.value : ℝ) := by
      exact_mod_cast hq.mass_lt
    rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ ((recordOrder_nodup lengths).filter _), hlt] at hh
    exact hh

theorem quantileRetainedIDs_paper {lengths masses : List Fraction} {retention : Fraction} {position : Nat}
    (hlen : masses.length = lengths.length)
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) :
    (quantileRetainedIDs lengths masses position).toFinset =
      BuyAtBulkTight.Rounding.retainedPaths (Finset.range lengths.length)
        (fun i => ((masses.getD i default).value : ℝ))
        (fun i => ((lengths.getD i default).value : ℝ))
        (quantileCutoff lengths position : ℝ) := by
  classical
  ext i
  rw [List.mem_toFinset, quantileRetainedIDs_exact hlen hfirst]
  simp only [BuyAtBulkTight.Rounding.retainedPaths, Finset.mem_filter, Finset.mem_range,
    Rat.cast_pos, Rat.cast_le]

open WordRAM WordRAM.Sep

def QuantilePaperMeaning (lengths masses : List Fraction) (retention : Fraction) (position : Nat) : Prop :=
  BuyAtBulkTight.Rounding.IsFiniteQuantile (Finset.range lengths.length)
      (fun i => ((masses.getD i default).value : ℝ))
      (fun i => ((lengths.getD i default).value : ℝ))
      (retention.value : ℝ) (quantileCutoff lengths position : ℝ) ∧
    (quantileRetainedIDs lengths masses position).toFinset =
      BuyAtBulkTight.Rounding.retainedPaths (Finset.range lengths.length)
        (fun i => ((masses.getD i default).value : ℝ))
        (fun i => ((lengths.getD i default).value : ℝ))
        (quantileCutoff lengths position : ℝ) ∧
    (quantileRetainedIDs lengths masses position).Nodup

def rationalQuantilePaperSpec (w : Nat) : Spec RationalQuantileInput where
  pre := (rationalQuantileSpec w).pre
  post := fun input args kept =>
    ⨆ (ln : Nat) (ld : Nat) (mn : Nat) (md : Nat) (lengthValues : Nat) (keys : Nat)
      (sortTemporary : Nat) (order : Nat) (massValues : Nat) (prefixes : Nat) (retained : Nat) (cutOut : Nat)
      (position : Nat) (scratch : List Nat),
    ⌜args = [ln, ld, mn, md, input.lengths.length, input.retention.numerator, input.retention.denominator,
        lengthValues, keys, sortTemporary, order, massValues, prefixes, retained, cutOut] ∧
      QuantilePaperMeaning input.lengths input.masses input.retention position ∧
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

/-- The same closed program returns the real finite quantile and the exact
positive-flow retained IDs used by the mathematical rounding interface. -/
theorem rationalQuantileProgram_paper_meets (w : Nat) :
    Meets w rationalQuantileProgram 0 ((rationalQuantilePaperSpec w).withCost
      fun input _ => rationalQuantileCost input.lengths.length) := by
  refine (rationalQuantileProgram_correct w).conseq
    (fun _ _ => Assn.le_mul_gc _) ?_
  intro input args kept
  refine le_trans ?_ (Assn.le_mul_gc ((rationalQuantilePaperSpec w).post input args kept))
  intro heap credits hpost
  simp only [Spec.withCost, rationalQuantileSpec, Assn.iSup_apply, mul_assoc, Assn.pure_mul_apply] at hpost
  obtain ⟨ln, ld, mn, md, lengthValues, keys, sortTemporary, order, massValues, prefixes,
    retained, cutOut, position, scratch, ⟨hargs, hfirst, hlen, hkept, hscratch⟩, hmem⟩ := hpost
  simp only [rationalQuantilePaperSpec, Assn.iSup_apply, mul_assoc, Assn.pure_mul_apply]
  exact ⟨ln, ld, mn, md, lengthValues, keys, sortTemporary, order, massValues, prefixes,
    retained, cutOut, position, scratch,
    ⟨hargs, ⟨quantileCutoff_real hlen hfirst, quantileRetainedIDs_paper hlen hfirst,
      quantileRetainedIDs_nodup _ _ _⟩, hkept, hscratch⟩, hmem⟩

end BuyAtBulkTight.Execution.ExactRational
