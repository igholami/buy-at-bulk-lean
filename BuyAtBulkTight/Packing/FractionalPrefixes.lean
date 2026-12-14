import BuyAtBulkTight.Packing.ThresholdPrefix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Positivity

/-!
# Fractional mass on fresh marked prefixes

The union bound is applied separately to one commodity.  In particular this
file never replaces commodity-wise opening constraints by an aggregate
multicommodity capacity constraint.
-/

namespace BuyAtBulkTight.Packing

open scoped BigOperators

variable {V P : Type*} [DecidableEq V]

def resourceLoad (paths : Finset P) (flow : P → ℝ) (uses : P → Finset V) (v : V) : ℝ :=
  ∑ p ∈ paths, if v ∈ uses p then flow p else 0

theorem resourceLoad_nonneg (paths : Finset P) (flow : P → ℝ) (uses : P → Finset V)
    (hf : ∀ p, 0 ≤ flow p) (v : V) : 0 ≤ resourceLoad paths flow uses v := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact hf p
  · exact le_rfl

theorem resourceLoad_mono {paths paths' : Finset P} (h : paths ⊆ paths')
    (flow : P → ℝ) (uses : P → Finset V) (hf : ∀ p, 0 ≤ flow p) (v : V) :
    resourceLoad paths flow uses v ≤ resourceLoad paths' flow uses v := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro p _ _
  split_ifs
  · exact hf p
  · exact le_rfl

theorem weighted_incidence_identity (paths : Finset P) (nodes : Finset V)
    (flow : P → ℝ) (uses : P → Finset V) (weight : V → ℝ) :
    (∑ p ∈ paths, flow p * ∑ v ∈ nodes.filter (fun v => v ∈ uses p), weight v) =
      ∑ v ∈ nodes, weight v * resourceLoad paths flow uses v := by
  unfold resourceLoad
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro p _
  by_cases hv : v ∈ uses p <;> simp [hv, mul_comm]

noncomputable def avoidingPaths (paths : Finset P) (uses : P → Finset V) (A : Finset V) :
    Finset P := paths.filter fun p => Disjoint (uses p) A

noncomputable def meetingPaths (paths : Finset P) (uses : P → Finset V) (A : Finset V) :
    Finset P := paths.filter fun p => ¬ Disjoint (uses p) A

theorem mass_split (paths : Finset P) (flow : P → ℝ) (uses : P → Finset V) (A : Finset V) :
    (∑ p ∈ paths, flow p) =
      (∑ p ∈ avoidingPaths paths uses A, flow p) +
      ∑ p ∈ meetingPaths paths uses A, flow p := by
  classical
  simp only [avoidingPaths, meetingPaths, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : Disjoint (uses p) A <;> simp [h]

/-- The retained mass of paths meeting an overlap is at most the sum of
openings on that overlap. -/
theorem meeting_mass_le_openings (paths : Finset P) (flow : P → ℝ)
    (uses : P → Finset V) (opening : V → ℝ) (A : Finset V)
    (hf : ∀ p, 0 ≤ flow p)
    (hload : ∀ v, resourceLoad paths flow uses v ≤ opening v) :
    (∑ p ∈ meetingPaths paths uses A, flow p) ≤ ∑ v ∈ A, opening v := by
  classical
  have hone : ∀ p ∈ meetingPaths paths uses A,
      flow p ≤ ∑ v ∈ A, if v ∈ uses p then flow p else 0 := by
    intro p hp
    have hmeet := (Finset.mem_filter.mp hp).2
    obtain ⟨v, hvA, hvp⟩ : ∃ v ∈ A, v ∈ uses p := by
      by_contra hn
      apply hmeet
      apply Finset.disjoint_left.mpr
      intro v hvp hvA
      exact hn ⟨v, hvA, hvp⟩
    calc
      flow p = (if v ∈ uses p then flow p else 0) := by simp [hvp]
      _ ≤ ∑ u ∈ A, if u ∈ uses p then flow p else 0 := by
        apply Finset.single_le_sum (fun u _ => ?_) hvA
        split_ifs
        · exact hf p
        · exact le_rfl
  calc
    (∑ p ∈ meetingPaths paths uses A, flow p)
      ≤ ∑ p ∈ meetingPaths paths uses A, ∑ v ∈ A,
          if v ∈ uses p then flow p else 0 := Finset.sum_le_sum hone
    _ = ∑ v ∈ A, resourceLoad (meetingPaths paths uses A) flow uses v := by
      rw [Finset.sum_comm]
      rfl
    _ ≤ ∑ v ∈ A, opening v := by
      apply Finset.sum_le_sum
      intro v _
      exact (resourceLoad_mono (Finset.filter_subset _ _) flow uses hf v).trans (hload v)

noncomputable def marks (paths : Finset P) (path : P → List V)
    (buying : V → ℝ) (τ : ℝ) : Finset V :=
  paths.biUnion fun p => (thresholdPrefix buying τ (path p)).toFinset

/-- Every retained path avoiding an overlap spends the threshold in capped
prices on fresh marks. -/
theorem avoiding_path_fresh_cost (paths : Finset P) (path : P → List V)
    (buying : V → ℝ) (τ : ℝ) (A : Finset V)
    (hb : ∀ v, 0 ≤ buying v) (hτ : 0 ≤ τ)
    (hnodup : ∀ p ∈ paths, (path p).Nodup)
    (hfull : ∀ p ∈ paths, τ ≤ listCost buying (path p))
    {p : P} (hp : p ∈ avoidingPaths paths (fun q => (path q).toFinset) A) :
    τ ≤ ∑ v ∈ (marks paths path buying τ \ A).filter
      (fun v => v ∈ (path p).toFinset), min (buying v) τ := by
  classical
  obtain ⟨hpret, hpavoid⟩ := Finset.mem_filter.mp hp
  have hsub : (thresholdPrefix buying τ (path p)).toFinset ⊆
      (marks paths path buying τ \ A).filter (fun v => v ∈ (path p).toFinset) := by
    intro v hv
    have hvp : v ∈ (path p).toFinset := by
      exact List.mem_toFinset.mpr (mem_of_mem_thresholdPrefix buying τ (List.mem_toFinset.mp hv))
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_sdiff.mpr
      constructor
      · exact Finset.mem_biUnion.mpr ⟨p, hpret, hv⟩
      · exact fun hvA => Finset.disjoint_left.mp hpavoid hvp hvA
    · exact hvp
  exact (threshold_le_prefix_finset_cost buying hb (path p) (hnodup p hpret)
      τ hτ (hfull p hpret)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_min (hb v) hτ))

/-- One accepted center contributes a fresh capped-price charge strictly
larger than `(ρ - δ) τ`.  The only overlap hypothesis is the algorithm's
opening-mass test. -/
theorem fresh_charge_lower (paths : Finset P) (path : P → List V)
    (flow : P → ℝ) (buying opening : V → ℝ) (τ ρ δ : ℝ) (A : Finset V)
    (hf : ∀ p, 0 ≤ flow p) (hb : ∀ v, 0 ≤ buying v) (hτ : 0 < τ)
    (hnodup : ∀ p ∈ paths, (path p).Nodup)
    (hfull : ∀ p ∈ paths, τ ≤ listCost buying (path p))
    (hmass : ρ ≤ ∑ p ∈ paths, flow p)
    (hload : ∀ v, resourceLoad paths flow (fun p => (path p).toFinset) v ≤ opening v)
    (hoverlap : (∑ v ∈ A, opening v) < δ) :
    (ρ - δ) * τ <
      ∑ v ∈ marks paths path buying τ \ A, min (buying v) τ * opening v := by
  classical
  let uses : P → Finset V := fun p => (path p).toFinset
  let good := avoidingPaths paths uses A
  let fresh := marks paths path buying τ \ A
  have hbad := meeting_mass_le_openings paths flow uses opening A hf hload
  have hsplit := mass_split paths flow uses A
  have hgood : ρ - δ < ∑ p ∈ good, flow p := by
    dsimp only [good]
    linarith
  have hgoodcost : (∑ p ∈ good, flow p) * τ ≤
      ∑ v ∈ fresh, min (buying v) τ * opening v := by
    calc
      (∑ p ∈ good, flow p) * τ = ∑ p ∈ good, flow p * τ := Finset.sum_mul ..
      _ ≤ ∑ p ∈ good, flow p *
          ∑ v ∈ fresh.filter (fun v => v ∈ uses p), min (buying v) τ := by
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (hf p)
        exact avoiding_path_fresh_cost paths path buying τ A hb hτ.le hnodup hfull hp
      _ = ∑ v ∈ fresh, min (buying v) τ * resourceLoad good flow uses v :=
        weighted_incidence_identity good fresh flow uses (fun v => min (buying v) τ)
      _ ≤ ∑ v ∈ fresh, min (buying v) τ * opening v := by
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ (le_min (hb v) hτ.le)
        exact (resourceLoad_mono (Finset.filter_subset _ _) flow uses hf v).trans (hload v)
  exact (mul_lt_mul_of_pos_right hgood hτ).trans_le hgoodcost

end BuyAtBulkTight.Packing
