import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.Linarith

/-!
# The marked prefix through the first threshold crossing

The final vertex is included even when its price exceeds the threshold.  This
is the prefix convention in the center-packing lemma of the manuscript.
-/

namespace BuyAtBulkTight.Packing

variable {V : Type*}

def listCost (b : V → ℝ) (p : List V) : ℝ := (p.map b).sum

@[simp] theorem listCost_nil (b : V → ℝ) : listCost b [] = 0 := rfl

@[simp] theorem listCost_cons (b : V → ℝ) (v : V) (p : List V) :
    listCost b (v :: p) = b v + listCost b p := rfl

theorem listCost_nonneg (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) (p : List V) :
    0 ≤ listCost b p := by
  induction p with
  | nil => simp
  | cons v p ih => simpa using add_nonneg (hb v) ih

@[simp] theorem listCost_append (b : V → ℝ) (p q : List V) :
    listCost b (p ++ q) = listCost b p + listCost b q := by
  simp [listCost]

theorem listCost_mono (b c : V → ℝ) (hbc : ∀ v, b v ≤ c v) (p : List V) :
    listCost b p ≤ listCost c p := by
  induction p with
  | nil => simp
  | cons v p ih => simpa using add_le_add (hbc v) ih

/-- Read a path until the accumulated price first reaches the threshold,
including the vertex at which it does. -/
noncomputable def thresholdPrefix (b : V → ℝ) : ℝ → List V → List V
  | _, [] => []
  | τ, v :: p => if τ ≤ 0 then [] else v :: thresholdPrefix b (τ - b v) p

@[simp] theorem thresholdPrefix_nil (b : V → ℝ) (τ : ℝ) :
    thresholdPrefix b τ [] = [] := rfl

theorem thresholdPrefix_of_nonpos (b : V → ℝ) {τ : ℝ} (hτ : τ ≤ 0) (p : List V) :
    thresholdPrefix b τ p = [] := by
  cases p <;> simp [thresholdPrefix, hτ]

theorem mem_of_mem_thresholdPrefix (b : V → ℝ) (τ : ℝ) {p : List V} {v : V}
    (hv : v ∈ thresholdPrefix b τ p) : v ∈ p := by
  induction p generalizing τ with
  | nil => simp at hv
  | cons u p ih =>
    by_cases hτ : τ ≤ 0
    · simp [thresholdPrefix, hτ] at hv
    · simp only [thresholdPrefix, ite_eq_right hτ, List.mem_cons] at hv ⊢
      exact hv.elim Or.inl (fun h => Or.inr (ih (τ - b u) h))

theorem thresholdPrefix_nodup (b : V → ℝ) (τ : ℝ) {p : List V} (hp : p.Nodup) :
    (thresholdPrefix b τ p).Nodup := by
  induction p generalizing τ with
  | nil => simp
  | cons v p ih =>
    obtain ⟨hv, hp⟩ := List.nodup_cons.mp hp
    by_cases hτ : τ ≤ 0
    · simp [thresholdPrefix, hτ]
    · simp only [thresholdPrefix, ite_eq_right hτ, List.nodup_cons]
      exact ⟨fun h => hv (mem_of_mem_thresholdPrefix b _ h), ih _ hp⟩

/-- Every mark has a witnessing prefix whose price strictly before the
marked vertex is below the threshold. -/
theorem marked_vertex_witness (b : V → ℝ) (τ : ℝ) {p : List V} {v : V}
    (hv : v ∈ thresholdPrefix b τ p) :
    ∃ before after, p = before ++ v :: after ∧ listCost b before < τ := by
  induction p generalizing τ with
  | nil => simp at hv
  | cons u p ih =>
    by_cases hτ : τ ≤ 0
    · simp [thresholdPrefix, hτ] at hv
    · simp only [thresholdPrefix, ite_eq_right hτ, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨[], p, rfl, by simpa using lt_of_not_ge hτ⟩
      · obtain ⟨before, after, hp, hb⟩ := ih (τ - b u) hv
        refine ⟨u :: before, after, by simp [hp], ?_⟩
        simp only [listCost_cons]
        linarith

/-- Buying the marked meeting vertex removes its possibly arbitrarily
large price from the witness prefix.  The length of the prefix is still
charged, including the meeting vertex. -/
theorem marked_vertex_residual_witness (b residual length : V → ℝ) (τ : ℝ)
    (hres : ∀ u, residual u ≤ b u) (hl : ∀ u, 0 ≤ length u)
    {p : List V} {v : V} (hzero : residual v = 0)
    (hv : v ∈ thresholdPrefix b τ p) :
    ∃ before after, p = before ++ v :: after ∧
      listCost residual (before ++ [v]) < τ ∧
      listCost length (before ++ [v]) ≤ listCost length p := by
  obtain ⟨before, after, hp, hb⟩ := marked_vertex_witness b τ hv
  refine ⟨before, after, hp, ?_, ?_⟩
  · simpa [hzero] using (listCost_mono residual b hres before).trans_lt hb
  · rw [hp]
    simp only [listCost_append, listCost_cons, listCost_nil, add_zero]
    linarith [listCost_nonneg length hl after]

/-- Capping the price of every marked vertex at the original threshold still
pays for that threshold.  A slightly stronger cap parameter makes induction
through an ordered path possible. -/
theorem threshold_le_capped_prefix_cost (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (p : List V) (τ cap : ℝ) (hτ : 0 ≤ τ) (hcap : τ ≤ cap)
    (hfull : τ ≤ listCost b p) :
    τ ≤ listCost (fun v => min (b v) cap) (thresholdPrefix b τ p) := by
  induction p generalizing τ with
  | nil => simpa using hfull
  | cons v p ih =>
    by_cases hzero : τ ≤ 0
    · simp [thresholdPrefix, hzero]
    · have hτpos : 0 < τ := lt_of_not_ge hzero
      simp only [thresholdPrefix, ite_eq_right hzero, listCost_cons]
      have hcap0 : 0 ≤ cap := hτ.trans hcap
      have hrest0 := listCost_nonneg (fun u => min (b u) cap)
        (fun u => le_min (hb u) hcap0) (thresholdPrefix b (τ - b v) p)
      by_cases hv : τ ≤ b v
      · exact (le_min hv hcap).trans (le_add_of_nonneg_right hrest0)
      · have hbτ : b v ≤ τ := (lt_of_not_ge hv).le
        have hrem0 : 0 ≤ τ - b v := sub_nonneg.mpr hbτ
        have hremcap : τ - b v ≤ cap := by linarith [hb v]
        have hremfull : τ - b v ≤ listCost b p := by
          change τ ≤ b v + listCost b p at hfull
          linarith
        have hrest := ih (τ - b v) hrem0 hremcap hremfull
        rw [min_eq_left (hbτ.trans hcap)]
        linarith

theorem threshold_le_prefix_cost (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (p : List V) (τ : ℝ) (hτ : 0 ≤ τ) (hfull : τ ≤ listCost b p) :
    τ ≤ listCost (fun v => min (b v) τ) (thresholdPrefix b τ p) :=
  threshold_le_capped_prefix_cost b hb p τ τ hτ le_rfl hfull

theorem threshold_le_prefix_finset_cost [DecidableEq V] (b : V → ℝ)
    (hb : ∀ v, 0 ≤ b v) (p : List V) (hp : p.Nodup)
    (τ : ℝ) (hτ : 0 ≤ τ) (hfull : τ ≤ listCost b p) :
    τ ≤ ∑ v ∈ (thresholdPrefix b τ p).toFinset, min (b v) τ := by
  rw [List.sum_toFinset _ (thresholdPrefix_nodup b τ hp)]
  exact threshold_le_prefix_cost b hb p τ hτ hfull

end BuyAtBulkTight.Packing
