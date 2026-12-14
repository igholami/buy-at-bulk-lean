import BuyAtBulkTight.Execution.RationalQuantileMeaning
import BuyAtBulkTight.Execution.RetainedMinimumMachine
import BuyAtBulkTight.Rounding.RetainedInstance

/-!
# The computed quantile and minimum select the paper's retained request

The representation relation concerns only the input records: their original
path IDs, flows, lengths, and buying costs. The cutoff and chosen ID come from
the quantile and minimum programs. In particular, the cheapest-path property,
retained mass, and common buying-budget bound are derived outputs.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open scoped BigOperators
open BuyAtBulkTight.Rounding

theorem quantileRetainedIDs_nonempty {lengths masses : List Fraction} {retention : Fraction}
    {position : Nat} (hlen : masses.length = lengths.length) (hpos : 0 < retention.value)
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) :
    0 < (quantileRetainedIDs lengths masses position).length := by
  have hq := quantileCutoff_real hlen hfirst
  have hmass : (retention.value : ℝ) ≤
      ∑ i ∈ (quantileRetainedIDs lengths masses position).toFinset,
        ((masses.getD i default).value : ℝ) := by
    rw [quantileRetainedIDs_paper hlen hfirst, retained_mass_eq]
    · exact hq.mass_ge
    · intro i
      exact_mod_cast (masses.getD i default).value_nonneg
  have hposR : (0 : ℝ) < retention.value := by exact_mod_cast hpos
  by_contra h
  have hz : quantileRetainedIDs lengths masses position = [] := List.length_eq_zero_iff.mp (by omega)
  simp only [hz, List.toFinset_nil, Finset.sum_empty] at hmass
  linarith

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {P : I → Type*} {lp : FinitePathLP G I P} {i : I} [DecidableEq (P i)]

/-- A faithful indexing of the supplied finite path records. No retained set,
quantile, minimum, or budget conclusion is assumed in this relation. -/
structure PathRecordEncoding (lp : FinitePathLP G I P) (i : I)
    [DecidableEq (P i)] (lengths masses buying : List Fraction) where
  decode : Nat → P i
  masses_length : masses.length = lengths.length
  buying_length : buying.length = lengths.length
  paths_eq : (Finset.range lengths.length).image decode = lp.paths i
  injective : Set.InjOn decode {j | j < lengths.length}
  flow_eq : ∀ j, j < lengths.length →
    lp.flow i (decode j) = ((masses.getD j default).value : ℝ)
  length_eq : ∀ j, j < lengths.length →
    lp.pathLength i (decode j) = ((lengths.getD j default).value : ℝ)
  buying_eq : ∀ j, j < lengths.length →
    lp.pathBuying i (decode j) = ((buying.getD j default).value : ℝ)

namespace PathRecordEncoding

variable {lengths masses buying : List Fraction}
  (encoding : PathRecordEncoding lp i lengths masses buying)

include encoding

omit [Fintype V] in
theorem decode_mem {j : Nat} (hj : j < lengths.length) :
    encoding.decode j ∈ lp.paths i := by
  rw [← encoding.paths_eq]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

omit [Fintype V] in
theorem exists_decode {p : P i} (hp : p ∈ lp.paths i) :
    ∃ j < lengths.length, encoding.decode j = p := by
  rw [← encoding.paths_eq] at hp
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hp
  exact ⟨j, Finset.mem_range.mp hj, he⟩

omit [Fintype V] in
theorem sum_decode (f : P i → ℝ) :
    (∑ p ∈ lp.paths i, f p) = ∑ j ∈ Finset.range lengths.length, f (encoding.decode j) := by
  rw [← encoding.paths_eq, Finset.sum_image]
  intro a ha b hb he
  exact encoding.injective (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) he

omit [Fintype V] in
theorem quantile {retention : Fraction} {position : Nat}
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) :
    IsFiniteQuantile (lp.paths i) (lp.flow i) (lp.pathLength i)
      (retention.value : ℝ) (quantileCutoff lengths position : ℝ) := by
  have hq := quantileCutoff_real encoding.masses_length hfirst
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨j, hj, he⟩ := hq.attained
    exact ⟨encoding.decode j, encoding.decode_mem (Finset.mem_range.mp hj),
      (encoding.length_eq j (Finset.mem_range.mp hj)).trans he⟩
  · have he : cumulativeMass (lp.paths i) (lp.flow i) (lp.pathLength i)
        (quantileCutoff lengths position : ℝ) =
      cumulativeMass (Finset.range lengths.length)
        (fun j => ((masses.getD j default).value : ℝ))
        (fun j => ((lengths.getD j default).value : ℝ))
        (quantileCutoff lengths position : ℝ) := by
      simp only [cumulativeMass, Finset.sum_filter]
      rw [encoding.sum_decode]
      apply Finset.sum_congr rfl
      intro j hj
      rw [encoding.length_eq j (Finset.mem_range.mp hj), encoding.flow_eq j (Finset.mem_range.mp hj)]
    rw [he]
    exact hq.mass_ge
  · have he : strictMass (lp.paths i) (lp.flow i) (lp.pathLength i)
        (quantileCutoff lengths position : ℝ) =
      strictMass (Finset.range lengths.length)
        (fun j => ((masses.getD j default).value : ℝ))
        (fun j => ((lengths.getD j default).value : ℝ))
        (quantileCutoff lengths position : ℝ) := by
      simp only [strictMass, Finset.sum_filter]
      rw [encoding.sum_decode]
      apply Finset.sum_congr rfl
      intro j hj
      rw [encoding.length_eq j (Finset.mem_range.mp hj), encoding.flow_eq j (Finset.mem_range.mp hj)]
    rw [he]
    exact hq.mass_lt

omit [Fintype V] in
theorem decode_retained_iff {retention : Fraction} {position j : Nat}
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) (hj : j < lengths.length) :
    encoding.decode j ∈ lp.retained (quantileCutoff lengths position : ℝ) i ↔
      j ∈ quantileRetainedIDs lengths masses position := by
  rw [quantileRetainedIDs_exact encoding.masses_length hfirst]
  simp only [FinitePathLP.retained, retainedPaths, Finset.mem_filter,
    encoding.decode_mem hj, encoding.flow_eq j hj, encoding.length_eq j hj,
    Rat.cast_pos, Rat.cast_le, hj, true_and]

omit [Fintype V] in
theorem retained_image {retention : Fraction} {position : Nat}
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) :
    (quantileRetainedIDs lengths masses position).toFinset.image encoding.decode =
      lp.retained (quantileCutoff lengths position : ℝ) i := by
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hmem := List.mem_toFinset.mp hj
    exact (encoding.decode_retained_iff hfirst
      ((quantileRetainedIDs_exact encoding.masses_length hfirst j).mp hmem).1).mpr hmem
  · intro hp
    obtain ⟨j, hj, rfl⟩ := encoding.exists_decode (Finset.mem_filter.mp hp).1
    exact Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr
      ((encoding.decode_retained_iff hfirst hj).mp hp), rfl⟩

omit [Fintype V] in
theorem selected_cheapest {retention : Fraction} {position chosen : Nat}
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position)
    (hchosen : chosen ∈ quantileRetainedIDs lengths masses position)
    (hmin : ∀ j ∈ quantileRetainedIDs lengths masses position,
      (scaledList buying).getD chosen 0 ≤ (scaledList buying).getD j 0) :
    ∀ p ∈ lp.retained (quantileCutoff lengths position : ℝ) i,
      lp.pathBuying i (encoding.decode chosen) ≤ lp.pathBuying i p := by
  have hc := ((quantileRetainedIDs_exact encoding.masses_length hfirst chosen).mp hchosen).1
  intro p hp
  obtain ⟨j, hj, rfl⟩ := encoding.exists_decode (Finset.mem_filter.mp hp).1
  have hm := hmin j ((encoding.decode_retained_iff hfirst hj).mp hp)
  have hb := (scaled_getD_order (qs := buying) (by rw [encoding.buying_length]; exact hc)
    (by rw [encoding.buying_length]; exact hj)).mp hm
  rw [encoding.buying_eq chosen hc, encoding.buying_eq j hj]
  exact_mod_cast hb

/-- Every field is derived for the cutoff and original path ID returned by the
programs. The weighted buying estimate uses the original LP capacities. -/
noncomputable def retainedRequest {retention : Fraction} {position chosen : Nat}
    (hpos : 0 < retention.value)
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position)
    (hchosen : chosen ∈ quantileRetainedIDs lengths masses position)
    (hmin : ∀ j ∈ quantileRetainedIDs lengths masses position,
      (scaledList buying).getD chosen 0 ≤ (scaledList buying).getD j 0) :
    RetainedRequest lp (retention.value : ℝ) i := by
  have hquantile := encoding.quantile hfirst
  have hc := ((quantileRetainedIDs_exact encoding.masses_length hfirst chosen).mp hchosen).1
  have hmem := (encoding.decode_retained_iff hfirst hc).mpr hchosen
  have hminimum := encoding.selected_cheapest hfirst hchosen hmin
  have hmass : (retention.value : ℝ) ≤
      ∑ p ∈ lp.retained (quantileCutoff lengths position : ℝ) i, lp.flow i p := by
    rw [FinitePathLP.retained, retained_mass_eq _ _ _ _ (lp.flow_nonneg i)]
    exact hquantile.mass_ge
  have hbudget : (∑ p ∈ lp.retained (quantileCutoff lengths position : ℝ) i,
      lp.flow i p * lp.pathBuying i p) ≤ lp.buyingBudget := by
    apply le_trans _ (lp.buyingMean_le_budget i)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => mul_nonneg (lp.flow_nonneg i p) (lp.pathBuying_nonneg i p))
  have hposR : (0 : ℝ) < retention.value := by exact_mod_cast hpos
  have hbuying : lp.pathBuying i (encoding.decode chosen) ≤ lp.buyingBudget / (retention.value : ℝ) := by
    obtain ⟨q, hq, _, hbuying⟩ := exists_cheapest_retained
      (lp.retained (quantileCutoff lengths position : ℝ) i) (lp.flow i) (lp.pathBuying i)
      (retention.value : ℝ) lp.buyingBudget (lp.flow_nonneg i) (lp.pathBuying_nonneg i)
      hposR hmass hbudget
    exact (hminimum q hq).trans hbuying
  exact ⟨(quantileCutoff lengths position : ℝ), encoding.decode chosen, hquantile,
    hmem, hminimum, hbuying, hmass⟩

@[simp] theorem retainedRequest_cutoff {retention : Fraction} {position chosen : Nat}
    (hpos : 0 < retention.value) (hfirst) (hchosen) (hmin) :
    (encoding.retainedRequest (position := position) (chosen := chosen) hpos hfirst hchosen hmin).cutoff =
      (quantileCutoff lengths position : ℝ) := rfl

@[simp] theorem retainedRequest_chosen {retention : Fraction} {position chosen : Nat}
    (hpos : 0 < retention.value) (hfirst) (hchosen) (hmin) :
    (encoding.retainedRequest (position := position) (chosen := chosen) hpos hfirst hchosen hmin).chosen =
      encoding.decode chosen := rfl

end PathRecordEncoding
end BuyAtBulkTight.Execution.ExactRational
