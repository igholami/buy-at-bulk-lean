import BuyAtBulkTight.Covering.TruncatedCharges
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Dedup

/-!
# A finite minimum-ratio greedy covering run

The run relation specifies each executed choice by its minimum-ratio guard.
Existence is proved by induction on the number of uncovered rows.  Charges
are defined when rows are first removed, and their sum is the actual buying
cost of the distinct vertices selected by the run.
-/

noncomputable section
namespace BuyAtBulkTight.Covering

open scoped BigOperators

variable {V R : Type*} [DecidableEq V] [DecidableEq R]

def incident (A : R → Finset V) (U : Finset R) (v : V) : Finset R :=
  U.filter fun r => v ∈ A r

def degree (A : R → Finset V) (U : Finset R) (v : V) : ℕ := (incident A U v).card

def ratio (A : R → Finset V) (buying : V → ℝ) (U : Finset R) (v : V) : ℝ :=
  buying v / degree A U v

omit [DecidableEq R] in
@[simp] theorem mem_incident (A : R → Finset V) (U : Finset R) (v : V) (r : R) :
    r ∈ incident A U v ↔ r ∈ U ∧ v ∈ A r := Finset.mem_filter

omit [DecidableEq R] in
theorem incident_subset (A : R → Finset V) (U : Finset R) (v : V) :
    incident A U v ⊆ U := Finset.filter_subset _ _

theorem incident_sdiff (A : R → Finset V) (U S : Finset R) (v : V) :
    incident A (U \ S) v = incident A U v \ S := by
  ext r
  simp only [mem_incident, Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  · intro h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩

inductive GreedyRun (A : R → Finset V) (buying : V → ℝ) :
    Finset R → List V → (R → ℝ) → Prop where
  | done : GreedyRun A buying ∅ [] (fun _ => 0)
  | step (U : Finset R) (v : V) (chosen : List V) (charge : R → ℝ)
      (positive : 0 < degree A U v)
      (minimal : ∀ w, 0 < degree A U w → ratio A buying U v ≤ ratio A buying U w)
      (tail : GreedyRun A buying (U \ incident A U v) chosen charge) :
      GreedyRun A buying U (v :: chosen)
        (fun r => if r ∈ incident A U v then ratio A buying U v else charge r)

/-- Every finite coverable family has a complete minimum-ratio greedy run. -/
theorem exists_greedyRun [Fintype V] (A : R → Finset V) (buying : V → ℝ)
    (U : Finset R) (coverable : ∀ r ∈ U, (A r).Nonempty) :
    ∃ chosen charge, GreedyRun A buying U chosen charge := by
  classical
  induction hcardU : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hU : U = ∅
    · subst U
      exact ⟨[], fun _ => 0, GreedyRun.done⟩
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
      let eligible := (Finset.univ : Finset V).filter fun v => 0 < degree A U v
      have helig : eligible.Nonempty := by
        obtain ⟨r, hr⟩ := hUne
        obtain ⟨v, hv⟩ := coverable r hr
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨r, (mem_incident A U v r).mpr ⟨hr, hv⟩⟩⟩⟩
      obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image eligible (ratio A buying U) helig
      have hpos : 0 < degree A U v := (Finset.mem_filter.mp hv).2
      have hcard : (U \ incident A U v).card < n := by
        have hsplit := Finset.card_sdiff_add_card_eq_card (incident_subset A U v)
        dsimp only [degree] at hpos
        omega
      obtain ⟨chosen, charge, hrun⟩ := ih (U \ incident A U v).card hcard
        (U \ incident A U v)
        (fun r hr => coverable r (Finset.mem_sdiff.mp hr).1) rfl
      exact ⟨v :: chosen, _, GreedyRun.step U v chosen charge hpos
        (fun w hw => hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)) hrun⟩

namespace GreedyRun

variable {A : R → Finset V} {buying : V → ℝ}
    {U : Finset R} {chosen : List V} {charge : R → ℝ}

theorem charge_nonneg (run : GreedyRun A buying U chosen charge)
    (hb : ∀ v, 0 ≤ buying v) (r : R) : 0 ≤ charge r := by
  induction run with
  | done => rfl
  | step U v chosen charge hpos hmin tail ih =>
    dsimp only
    split_ifs
    · exact div_nonneg (hb v) (Nat.cast_nonneg _)
    · exact ih

theorem charge_zero_outside (run : GreedyRun A buying U chosen charge)
    {r : R} (hr : r ∉ U) : charge r = 0 := by
  induction run with
  | done => rfl
  | step U v chosen charge hpos hmin tail ih =>
    have hn : r ∉ incident A U v := fun h => hr (incident_subset A U v h)
    simp only [ite_eq_right hn]
    exact ih (fun h => hr (Finset.mem_sdiff.mp h).1)

theorem selected_witness (run : GreedyRun A buying U chosen charge)
    {v : V} (hv : v ∈ chosen) : ∃ r ∈ U, v ∈ A r := by
  induction run with
  | done => simp at hv
  | step U w chosen charge hpos hmin tail ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
      exact ⟨r, (mem_incident A U v r).mp hr⟩
    · obtain ⟨r, hr, hvr⟩ := ih hv
      exact ⟨r, (Finset.mem_sdiff.mp hr).1, hvr⟩

theorem covers (run : GreedyRun A buying U chosen charge)
    {r : R} (hr : r ∈ U) : ∃ v ∈ chosen, v ∈ A r := by
  induction run with
  | done => simp at hr
  | step U v chosen charge hpos hmin tail ih =>
    by_cases hv : v ∈ A r
    · exact ⟨v, List.mem_cons_self, hv⟩
    · have hrest : r ∈ U \ incident A U v :=
        Finset.mem_sdiff.mpr ⟨hr, by simpa only [mem_incident, not_and] using fun _ => hv⟩
      obtain ⟨w, hw, hwr⟩ := ih hrest
      exact ⟨w, List.mem_cons_of_mem _ hw, hwr⟩

theorem chosen_nodup (run : GreedyRun A buying U chosen charge) : chosen.Nodup := by
  induction run with
  | done => simp
  | step U v chosen charge hpos hmin tail ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hv
    obtain ⟨r, hr, hvr⟩ := tail.selected_witness hv
    obtain ⟨hrU, hrnot⟩ := Finset.mem_sdiff.mp hr
    exact hrnot ((mem_incident A U v r).mpr ⟨hrU, hvr⟩)

end GreedyRun

theorem sum_piecewise_partition (U S : Finset R) (hS : S ⊆ U) (a : ℝ) (f : R → ℝ) :
    (∑ r ∈ U, if r ∈ S then a else f r) =
      (S.card : ℝ) * a + ∑ r ∈ U \ S, f r := by
  classical
  have hyes : U.filter (fun r => r ∈ S) = S := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have hno : U.filter (fun r => r ∉ S) = U \ S := by
    ext r
    simp
  rw [Finset.sum_ite, hyes, hno]
  simp

namespace GreedyRun

variable {A : R → Finset V} {buying : V → ℝ}
    {U : Finset R} {chosen : List V} {charge : R → ℝ}

theorem charge_sum_eq_listCost (run : GreedyRun A buying U chosen charge) :
    (∑ r ∈ U, charge r) = (chosen.map buying).sum := by
  induction run with
  | done => simp
  | step U v chosen charge hpos hmin tail ih =>
    rw [sum_piecewise_partition U (incident A U v) (incident_subset A U v)]
    have hd : (degree A U v : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
    have hp : ((incident A U v).card : ℝ) * ratio A buying U v = buying v := by
      dsimp only [ratio, degree] at hd ⊢
      exact mul_div_cancel₀ _ hd
    rw [hp, ih]
    rfl

theorem charge_sum_eq_buyingCost (run : GreedyRun A buying U chosen charge) :
    (∑ r ∈ U, charge r) = ∑ v ∈ chosen.toFinset, buying v := by
  rw [List.sum_toFinset _ run.chosen_nodup]
  exact run.charge_sum_eq_listCost

end GreedyRun

end BuyAtBulkTight.Covering
