import BuyAtBulkTight.Spanner.StarSelection

set_option autoImplicit false

/-!
# Star merges computed from the candidate links

The actual first-incident-candidate algorithm produces the coloring, the
disjoint stars, and their potential decrease; none is assumed as input.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def firstNeighbor (es : List (V × V)) (v : V) : V :=
  match firstIncident v es with
  | none => v
  | some e => if v = e.1 then e.2 else e.1

noncomputable def firstActivity (es : List (V × V)) (weight : V × V → ℝ)
    (v : V) : ℝ :=
  match firstIncident v es with
  | none => 0
  | some e => weight e

theorem firstNeighbor_adj (es : List (V × V))
    (hproper : ∀ e ∈ es, e.1 ≠ e.2) (v : V)
    (hne : firstNeighbor es v ≠ v) :
    (firstCandidateForest ∅ ⊥ es).Adj v (firstNeighbor es v) := by
  cases he : firstIncident v es with
  | none => simp [firstNeighbor, he] at hne
  | some e =>
    have hm := firstIncident_mem he
    have hadj := chosen_candidate_is_edge es ∅ ⊥ v (by simp) e he (hproper e hm.1)
    simp only [firstNeighbor, he]
    by_cases hv : v = e.1
    · simpa [hv] using hadj
    · simp only [if_neg hv]
      have hv2 : v = e.2 := hm.2.resolve_left hv
      simpa only [hv2] using hadj.symm

theorem firstActivity_zero_of_self (es : List (V × V))
    (hproper : ∀ e ∈ es, e.1 ≠ e.2) (weight : V × V → ℝ) (v : V)
    (heq : firstNeighbor es v = v) : firstActivity es weight v = 0 := by
  cases he : firstIncident v es with
  | none => simp [firstActivity, he]
  | some e =>
    have hm := firstIncident_mem he
    have hp := hproper e hm.1
    simp only [firstNeighbor, he] at heq
    by_cases hv : v = e.1
    · simp only [if_pos hv] at heq
      exact False.elim (hp (hv.symm.trans heq.symm))
    · simp only [if_neg hv] at heq
      exact False.elim (hv heq.symm)

theorem firstActivity_le_endpoints (es : List (V × V))
    (weight : V × V → ℝ) (m : V → ℝ) (hm : ∀ v, 0 ≤ m v)
    (hends : ∀ e ∈ es, weight e ≤ m e.1 ∧ weight e ≤ m e.2) (v : V) :
    firstActivity es weight v ≤ m v ∧
      firstActivity es weight v ≤ m (firstNeighbor es v) := by
  cases he : firstIncident v es with
  | none => simpa [firstActivity, firstNeighbor, he] using And.intro (hm v) (hm v)
  | some e =>
    have hmem := firstIncident_mem he
    have hb := hends e hmem.1
    simp only [firstActivity, firstNeighbor, he]
    by_cases hv : v = e.1
    · simpa [hv] using hb
    · have hv2 : v = e.2 := hmem.2.resolve_left hv
      rw [if_neg hv, hv2]
      exact ⟨hb.2,hb.1⟩

/-- Every required star datum follows from the finite candidate list and
the bounds of its weights by the two endpoint cluster maxima. -/
theorem candidate_stars_exist (es : List (V × V))
    (hproper : ∀ e ∈ es, e.1 ≠ e.2)
    (weight : V × V → ℝ) (m : V → ℝ) (hm : ∀ v, 0 ≤ m v)
    (hends : ∀ e ∈ es, weight e ≤ m e.1 ∧ weight e ≤ m e.2) :
    ∃ leaves : Finset V,
      (∀ v ∈ leaves, firstNeighbor es v ∉ leaves) ∧
      (∑ v, firstActivity es weight v) ≤
        2 * ((∑ v, m v) - mergedPotential leaves (firstNeighbor es) m) := by
  apply exists_half_activity_stars (candidateColoring es) (firstNeighbor es)
    m (firstActivity es weight)
  · exact firstActivity_zero_of_self es hproper weight
  · intro v hv
    exact Ne.symm ((candidateColoring es).valid (firstNeighbor_adj es hproper v hv))
  · intro v
    exact (firstActivity_le_endpoints es weight m hm hends v).1
  · intro v
    exact (firstActivity_le_endpoints es weight m hm hends v).2

/-- Decreasing candidate order makes the computed activities dominate
every incident candidate weight. -/
theorem candidate_activity_ge (es : List (V × V)) (weight : V × V → ℝ)
    (hs : es.Pairwise (fun e f => weight f ≤ weight e))
    (v : V) (e : V × V) (he : e ∈ es) (hi : incident v e) :
    weight e ≤ firstActivity es weight v := by
  obtain ⟨f,hf⟩ := firstIncident_exists ⟨e,he,hi⟩
  simpa [firstActivity, hf] using firstIncident_max weight hs hf e he hi

end BuyAtBulkTight.Spanner
