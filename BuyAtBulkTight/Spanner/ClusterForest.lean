import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# The forest of first incident candidates

Process all candidate links in one common order. A link is retained exactly
when it is the first candidate incident to at least one of its endpoints.
At that moment at least one endpoint is isolated in the graph already built.
This gives a direct inductive proof of acyclicity, including arbitrary ties
and parallel candidate links, without assuming a forest as input.
-/

namespace BuyAtBulkTight.Spanner

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- The candidate list is already in the common priority order. -/
def firstCandidateForest (seen : Finset V) (G : SimpleGraph V) :
    List (V × V) → SimpleGraph V
  | [] => G
  | e :: es =>
      let nextSeen := insert e.1 (insert e.2 seen)
      let nextGraph := if e.1 ∈ seen ∧ e.2 ∈ seen then G
        else G ⊔ SimpleGraph.edge e.1 e.2
      firstCandidateForest nextSeen nextGraph es

def incident (v : V) (e : V × V) : Prop := v = e.1 ∨ v = e.2

instance (v : V) (e : V × V) : Decidable (incident v e) :=
  inferInstanceAs (Decidable (v = e.1 ∨ v = e.2))

/-- The actual candidate chosen by a vertex, before any star is selected. -/
def firstIncident (v : V) : List (V × V) → Option (V × V)
  | [] => none
  | e :: es => if incident v e then some e else firstIncident v es

theorem firstIncident_mem {v : V} {es : List (V × V)} {e : V × V}
    (h : firstIncident v es = some e) : e ∈ es ∧ incident v e := by
  induction es with
  | nil => simp [firstIncident] at h
  | cons f fs ih =>
    by_cases hf : incident v f
    · simp only [firstIncident, if_pos hf, Option.some.injEq] at h
      subst e
      exact ⟨by simp, hf⟩
    · simp only [firstIncident, if_neg hf] at h
      obtain ⟨hm, hi⟩ := ih h
      exact ⟨by simp [hm], hi⟩

theorem firstIncident_exists {v : V} {es : List (V × V)}
    (h : ∃ e ∈ es, incident v e) : ∃ e, firstIncident v es = some e := by
  induction es with
  | nil => simpa using h
  | cons f fs ih =>
    by_cases hf : incident v f
    · exact ⟨f, by simp [firstIncident, hf]⟩
    · obtain ⟨e, he, hi⟩ := h
      have he' : e ∈ fs := by
        rcases List.mem_cons.mp he with rfl | hm
        · exact False.elim (hf hi)
        · exact hm
      obtain ⟨e', he'⟩ := ih ⟨e, he', hi⟩
      exact ⟨e', by simpa [firstIncident, hf] using he'⟩

/-- Common decreasing order makes the chosen candidate attain the largest
incident weight, even with ties. -/
theorem firstIncident_max {v : V} {es : List (V × V)} {e : V × V}
    (weight : V × V → ℝ)
    (hs : es.Pairwise (fun e f => weight f ≤ weight e))
    (he : firstIncident v es = some e) :
    ∀ f ∈ es, incident v f → weight f ≤ weight e := by
  induction es with
  | nil => simp [firstIncident] at he
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := List.pairwise_cons.mp hs
    by_cases hgi : incident v g
    · simp only [firstIncident, if_pos hgi, Option.some.injEq] at he
      subst e
      intro f hf _
      rcases List.mem_cons.mp hf with rfl | hf
      · exact le_rfl
      · exact hg f hf
    · simp only [firstIncident, if_neg hgi] at he
      intro f hf hfi
      rcases List.mem_cons.mp hf with rfl | hf
      · exact False.elim (hgi hfi)
      · exact ih hgs he f hf hfi

/-- All endpoints of old links have already appeared in the candidate list. -/
def SupportedOn (G : SimpleGraph V) (seen : Finset V) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → v ∈ seen ∧ w ∈ seen

theorem supportedOn_mono {G : SimpleGraph V} {s t : Finset V}
    (h : SupportedOn G s) (hst : s ⊆ t) : SupportedOn G t := by
  intro v w hvw
  exact ⟨hst (h hvw).1, hst (h hvw).2⟩

theorem supportedOn_sup_edge {G : SimpleGraph V} {seen : Finset V}
    (h : SupportedOn G seen) (v w : V) :
    SupportedOn (G ⊔ SimpleGraph.edge v w) (insert v (insert w seen)) := by
  intro x y hxy
  rcases hxy with hxy | hxy
  · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h hxy).1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h hxy).2)⟩
  · simp only [SimpleGraph.edge_adj] at hxy
    rcases hxy with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp

theorem not_reachable_of_fresh_left {G : SimpleGraph V} {seen : Finset V}
    (h : SupportedOn G seen) {v w : V} (hv : v ∉ seen) (hne : v ≠ w) :
    ¬ G.Reachable v w := by
  apply SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hne
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hv (h hx).1

theorem firstCandidateForest_acyclic (es : List (V × V))
    (seen : Finset V) (G : SimpleGraph V)
    (hG : G.IsAcyclic) (hs : SupportedOn G seen) :
    (firstCandidateForest seen G es).IsAcyclic := by
  induction es generalizing seen G with
  | nil => exact hG
  | cons e es ih =>
    rcases e with ⟨v,w⟩
    simp only [firstCandidateForest]
    by_cases hseen : v ∈ seen ∧ w ∈ seen
    · simp only [if_pos hseen]
      exact ih _ G hG (supportedOn_mono hs (by intro x hx; simp [hx]))
    · simp only [if_neg hseen]
      apply ih
      · by_cases heq : v = w
        · simpa [heq] using hG
        · apply hG.sup_edge_of_not_reachable
          by_cases hv : v ∈ seen
          · have hw : w ∉ seen := fun hw => hseen ⟨hv, hw⟩
            exact fun hreach =>
              not_reachable_of_fresh_left hs hw (Ne.symm heq) hreach.symm
          · exact not_reachable_of_fresh_left hs hv heq
      · exact supportedOn_sup_edge hs v w

theorem firstCandidateForest_mono (es : List (V × V))
    (seen : Finset V) (G : SimpleGraph V) :
    G ≤ firstCandidateForest seen G es := by
  induction es generalizing seen G with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [firstCandidateForest]
    split_ifs
    · exact ih _ _
    · exact le_sup_left.trans (ih _ _)

theorem chosen_candidate_is_edge (es : List (V × V)) (seen : Finset V)
    (G : SimpleGraph V) (v : V) (hv : v ∉ seen) (e : V × V)
    (he : firstIncident v es = some e) (hne : e.1 ≠ e.2) :
    (firstCandidateForest seen G es).Adj e.1 e.2 := by
  induction es generalizing seen G with
  | nil => simp [firstIncident] at he
  | cons f fs ih =>
    by_cases hf : incident v f
    · simp only [firstIncident, if_pos hf, Option.some.injEq] at he
      subst e
      have hnot : ¬ (f.1 ∈ seen ∧ f.2 ∈ seen) := by
        intro hm
        rcases hf with rfl | rfl
        · exact hv hm.1
        · exact hv hm.2
      simp only [firstCandidateForest, if_neg hnot]
      apply firstCandidateForest_mono fs _ _
      exact Or.inr (by simp [SimpleGraph.edge_adj, hne])
    · simp only [firstIncident, if_neg hf] at he
      have hv' : v ∉ insert f.1 (insert f.2 seen) := by
        simp only [Finset.mem_insert]
        intro hm
        rcases hm with hm | hm | hm
        · exact hf (Or.inl hm)
        · exact hf (Or.inr hm)
        · exact hv hm
      simp only [firstCandidateForest]
      exact ih _ _ hv' he

/-- The first edge of the supplied suffix that meets a fresh vertex is kept. -/
theorem first_incident_retained (es : List (V × V))
    (seen : Finset V) (G : SimpleGraph V) (v : V) (hv : v ∉ seen)
    (before after : List (V × V)) (e : V × V)
    (hlist : es = before ++ e :: after)
    (hbefore : ∀ f ∈ before, v ≠ f.1 ∧ v ≠ f.2)
    (he : v = e.1 ∨ v = e.2) (hne : e.1 ≠ e.2) :
    (firstCandidateForest seen G es).Adj e.1 e.2 := by
  subst es
  induction before generalizing seen G with
  | nil =>
    simp only [List.nil_append, firstCandidateForest]
    have hnot : ¬ (e.1 ∈ seen ∧ e.2 ∈ seen) := by
      intro h
      rcases he with rfl | rfl
      · exact hv h.1
      · exact hv h.2
    simp only [if_neg hnot]
    apply firstCandidateForest_mono after _ _
    exact Or.inr (by simp [SimpleGraph.edge_adj, hne])
  | cons f fs ih =>
    simp only [List.cons_append, firstCandidateForest]
    have hf := hbefore f (by simp)
    have hv' : v ∉ insert f.1 (insert f.2 seen) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hf.1, hf.2, hv⟩
    apply ih _ _ hv'
    intro g hg
    exact hbefore g (by simp [hg])

/-- The forest construction therefore supplies an actual two-coloring. -/
noncomputable def candidateColoring (es : List (V × V)) :
    (firstCandidateForest ∅ ⊥ es).Coloring (Fin 2) :=
  (firstCandidateForest_acyclic es ∅ ⊥ SimpleGraph.isAcyclic_bot
    (by intro v w hvw; exact False.elim hvw)).coloringTwo

/-- One side of any two-coloring carries at least half the total activity. -/
theorem exists_heavy_color [Fintype V] (color : V → Fin 2) (a : V → ℝ) :
    ∃ c : Fin 2, (∑ v, a v) ≤
      2 * (∑ v ∈ Finset.univ.filter (fun v => color v = c), a v) := by
  classical
  let s := Finset.univ.filter (fun v => color v = 0)
  let t := Finset.univ.filter (fun v => color v = 1)
  have hsum : (∑ v, a v) = (∑ v ∈ s, a v) + ∑ v ∈ t, a v := by
    rw [← Finset.sum_union]
    · congr 1
      ext v
      have hc := (color v).isLt
      simp only [s, t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Fin.ext_iff]
      change True ↔ (color v : ℕ) = 0 ∨ (color v : ℕ) = 1
      constructor
      · intro _
        omega
      · intro _
        trivial
    · apply Finset.disjoint_left.mpr
      intro v hv ht
      have h0 : color v = 0 := (Finset.mem_filter.mp hv).2
      have h1 : color v = 1 := (Finset.mem_filter.mp ht).2
      omega
  by_cases h : (∑ v ∈ s, a v) ≤ ∑ v ∈ t, a v
  · refine ⟨1, ?_⟩
    change (∑ v, a v) ≤ 2 * ∑ v ∈ t, a v
    linarith
  · refine ⟨0, ?_⟩
    change (∑ v, a v) ≤ 2 * ∑ v ∈ s, a v
    linarith

end BuyAtBulkTight.Spanner
