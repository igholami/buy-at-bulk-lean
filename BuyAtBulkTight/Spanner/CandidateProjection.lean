import BuyAtBulkTight.Spanner.CandidateStars
import BuyAtBulkTight.Spanner.TreeFamily
import Mathlib.Data.List.Sort

set_option autoImplicit false

/-!
# Retaining concrete link witnesses in the star construction

Parallel tree links are grouped only for ordering cluster pairs. Each pair
keeps an attained maximum and a concrete affordable link attaining it.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators NNReal
variable {K E : Type} [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E]

namespace CandidateProjection

def fiber (valid : Finset E) (ends : E → K × K) (pair : K × K) : Finset E :=
  valid.filter (fun e => ends e = pair)

def pairs (valid : Finset E) (ends : E → K × K) : Finset (K × K) := valid.image ends

noncomputable def weight (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0)
    (pair : K × K) : ℝ≥0 := (fiber valid ends pair).sup w

theorem fiber_nonempty (valid : Finset E) (ends : E → K × K)
    (pair : K × K) (hp : pair ∈ pairs valid ends) : (fiber valid ends pair).Nonempty := by
  obtain ⟨e,he,hpair⟩ := Finset.mem_image.mp hp
  exact ⟨e,Finset.mem_filter.mpr ⟨he,hpair⟩⟩

theorem attained (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0)
    (pair : K × K) (hp : pair ∈ pairs valid ends) :
    ∃ e ∈ valid, ends e = pair ∧ weight valid ends w pair = w e := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup (fiber valid ends pair)
    (fiber_nonempty valid ends pair hp) w
  exact ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2,hw⟩

theorem individual_le (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0)
    (e : E) (he : e ∈ valid) : w e ≤ weight valid ends w (ends e) :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨he,rfl⟩)

noncomputable def ordered (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0) :
    List (K × K) :=
  (pairs valid ends).toList.mergeSort
    (fun a b => decide (weight valid ends w b ≤ weight valid ends w a))

theorem mem_ordered (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0)
    (pair : K × K) : pair ∈ ordered valid ends w ↔ pair ∈ pairs valid ends := by
  unfold ordered
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

theorem ordered_decreasing (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0) :
    (ordered valid ends w).Pairwise
      (fun a b => (weight valid ends w b : ℝ) ≤ weight valid ends w a) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : K × K => decide (weight valid ends w b ≤ weight valid ends w a))
    (fun a b c hab hbc => by
      simpa only [decide_eq_true_eq] using
        le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (pairs valid ends).toList
  simpa only [ordered, decide_eq_true_eq, NNReal.coe_le_coe] using h

theorem ordered_proper (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0)
    (hproper : ∀ e ∈ valid, (ends e).1 ≠ (ends e).2) :
    ∀ pair ∈ ordered valid ends w, pair.1 ≠ pair.2 := by
  intro pair hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ((mem_ordered valid ends w pair).mp hp)
  exact hproper e he

theorem weight_endpoint_bounds (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0)
    (m : K → ℝ) (hends : ∀ e ∈ valid, (w e : ℝ) ≤ m (ends e).1 ∧
      (w e : ℝ) ≤ m (ends e).2) :
    ∀ pair ∈ ordered valid ends w,
      (weight valid ends w pair : ℝ) ≤ m pair.1 ∧
      (weight valid ends w pair : ℝ) ≤ m pair.2 := by
  intro pair hp
  obtain ⟨e,he,heq,hw⟩ := attained valid ends w pair ((mem_ordered valid ends w pair).mp hp)
  rw [hw, ← heq]
  exact hends e he

theorem computed_activity_dominates (valid : Finset E) (ends : E → K × K)
    (w : E → ℝ≥0) (v : K) (e : E) (he : e ∈ valid)
    (hv : v = (ends e).1 ∨ v = (ends e).2) :
    (w e : ℝ) ≤ firstActivity (ordered valid ends w)
      (fun pair => weight valid ends w pair) v := by
  have hmem : ends e ∈ ordered valid ends w :=
    (mem_ordered valid ends w _).mpr (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have h := candidate_activity_ge (ordered valid ends w)
    (fun pair => (weight valid ends w pair : ℝ)) (ordered_decreasing valid ends w)
    v (ends e) hmem hv
  exact le_trans (show (w e : ℝ) ≤ weight valid ends w (ends e) from individual_le valid ends w e he) h

theorem stars_exist (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0)
    (hproper : ∀ e ∈ valid, (ends e).1 ≠ (ends e).2)
    (m : K → ℝ) (hm : ∀ v, 0 ≤ m v)
    (hends : ∀ e ∈ valid, (w e : ℝ) ≤ m (ends e).1 ∧ (w e : ℝ) ≤ m (ends e).2) :
    ∃ leaves : Finset K,
      (∀ v ∈ leaves, firstNeighbor (ordered valid ends w) v ∉ leaves) ∧
      (∑ v, firstActivity (ordered valid ends w) (fun p => weight valid ends w p) v) ≤
        2 * ((∑ v, m v) - mergedPotential leaves (firstNeighbor (ordered valid ends w)) m) :=
  candidate_stars_exist (ordered valid ends w) (ordered_proper valid ends w hproper)
    (fun p => weight valid ends w p) m hm (weight_endpoint_bounds valid ends w m hends)

/-- Every selected neighbor retains a concrete maximizing input link. -/
theorem chosen_witness (valid : Finset E) (ends : E → K × K) (w : E → ℝ≥0)
    (v : K) (hne : firstNeighbor (ordered valid ends w) v ≠ v) :
    ∃ e ∈ valid,
      (((ends e).1 = v ∧ (ends e).2 = firstNeighbor (ordered valid ends w) v) ∨
       ((ends e).2 = v ∧ (ends e).1 = firstNeighbor (ordered valid ends w) v)) ∧
      (w e : ℝ) = firstActivity (ordered valid ends w) (fun p => weight valid ends w p) v := by
  cases he : firstIncident v (ordered valid ends w) with
  | none => exact False.elim (hne (by simp [firstNeighbor,he]))
  | some pair =>
    have hp := firstIncident_mem he
    obtain ⟨e,hevalid,hepair,hweight⟩ := attained valid ends w pair
      ((mem_ordered valid ends w pair).mp hp.1)
    refine ⟨e,hevalid,?_,?_⟩
    · rw [hepair]
      by_cases hv : v = pair.1
      · exact Or.inl ⟨hv.symm,by simp only [firstNeighbor,he,ite_eq_left hv]⟩
      · have hv2 : v = pair.2 := hp.2.resolve_left hv
        exact Or.inr ⟨hv2.symm,by simp only [firstNeighbor,he,ite_eq_right hv]⟩
    · simp only [firstActivity,he]
      exact congrArg (fun z : ℝ≥0 => (z : ℝ)) hweight.symm

end CandidateProjection
end BuyAtBulkTight.Spanner
