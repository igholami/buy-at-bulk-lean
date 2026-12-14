import BuyAtBulkTight.Rounding.OutputModel
import BuyAtBulkTight.Packing.FractionalPrefixes
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
Actual simultaneous deletion and renormalization of path flows. The opening
constraint is maintained separately for every commodity. This supplies the
resource restriction used by the fractional optimization algorithms.
-/
noncomputable section
namespace BuyAtBulkTight.Solver.Deletion
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

def removedOpening (lp : FinitePathLP G (Fin h) P) (S : Finset V) : ℝ :=
  ∑ v ∈ S, lp.opening v

def removedBuying (lp : FinitePathLP G (Fin h) P) (S : Finset V) : ℝ :=
  ∑ v ∈ S, lp.buying v * lp.opening v

def keptPaths (lp : FinitePathLP G (Fin h) P) (S : Finset V) (i : Fin h) : Finset (P i) :=
  avoidingPaths (lp.paths i) (fun p => (lp.path i p).val.support.toFinset) S

def keptMass (lp : FinitePathLP G (Fin h) P) (S : Finset V) (i : Fin h) : ℝ :=
  ∑ p ∈ keptPaths lp S i, lp.flow i p

theorem removedOpening_nonneg (lp : FinitePathLP G (Fin h) P) (S : Finset V) :
    0 ≤ removedOpening lp S := Finset.sum_nonneg fun v _ => lp.opening_nonneg v

theorem keptPaths_subset (lp : FinitePathLP G (Fin h) P) (S : Finset V) (i : Fin h) :
    keptPaths lp S i ⊆ lp.paths i := Finset.filter_subset _ _

theorem keptMass_lower (lp : FinitePathLP G (Fin h) P) (S : Finset V) (i : Fin h) :
    1 - removedOpening lp S ≤ keptMass lp S i := by
  have split := mass_split (lp.paths i) (lp.flow i)
    (fun p => (lp.path i p).val.support.toFinset) S
  have bound := meeting_mass_le_openings (lp.paths i) (lp.flow i)
    (fun p => (lp.path i p).val.support.toFinset) lp.opening S
    (lp.flow_nonneg i) (lp.capacity i)
  rw [lp.unit i] at split
  change 1 - (∑ v ∈ S,lp.opening v) ≤
    ∑ p ∈ avoidingPaths (lp.paths i) (fun p => (lp.path i p).val.support.toFinset) S,
      lp.flow i p
  linarith

theorem keptMass_pos (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) (i : Fin h) : 0 < keptMass lp S i :=
  lt_of_lt_of_le (sub_pos.mpr hq) (keptMass_lower lp S i)

theorem kept_load_le_mass (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (i : Fin h) (v : V) :
    resourceLoad (keptPaths lp S i) (lp.flow i)
      (fun p => (lp.path i p).val.support.toFinset) v ≤ keptMass lp S i := by
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · exact le_rfl
  · exact lp.flow_nonneg i p

theorem kept_load_le_opening (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (i : Fin h) (v : V) :
    resourceLoad (keptPaths lp S i) (lp.flow i)
      (fun p => (lp.path i p).val.support.toFinset) v ≤ lp.opening v :=
  (resourceLoad_mono (keptPaths_subset lp S i) _ _ (lp.flow_nonneg i) v).trans (lp.capacity i v)

theorem kept_load_zero (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (i : Fin h) (v : V) (hv : v ∈ S) :
    resourceLoad (keptPaths lp S i) (lp.flow i)
      (fun p => (lp.path i p).val.support.toFinset) v = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have dis := (Finset.mem_filter.mp hp).2
  have avoid : v ∉ (lp.path i p).val.support.toFinset :=
    fun hpv => Finset.disjoint_left.mp dis hpv hv
  simp only [ite_eq_right avoid]

def deletedOpening (lp : FinitePathLP G (Fin h) P) (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 0 else min 1 (lp.opening v / (1-removedOpening lp S))

theorem scaled_load (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (i : Fin h) (v : V) :
    resourceLoad (keptPaths lp S i) (fun p => lp.flow i p / keptMass lp S i)
      (fun p => (lp.path i p).val.support.toFinset) v =
    resourceLoad (keptPaths lp S i) (lp.flow i)
      (fun p => (lp.path i p).val.support.toFinset) v / keptMass lp S i := by
  unfold resourceLoad
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- The surviving paths, actual rescaled flows, and capped openings. -/
def deleteResources (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) : FinitePathLP G (Fin h) P where
  source := lp.source
  target := lp.target
  paths := keptPaths lp S
  path := lp.path
  flow := fun i p => lp.flow i p / keptMass lp S i
  buying := lp.buying
  length := lp.length
  opening := deletedOpening lp S
  buying_nonneg := lp.buying_nonneg
  length_nonneg := lp.length_nonneg
  opening_nonneg v := by
    unfold deletedOpening
    split_ifs
    · exact le_rfl
    · exact le_min zero_le_one (div_nonneg (lp.opening_nonneg v) (sub_pos.mpr hq).le)
  opening_le_one v := by
    unfold deletedOpening
    split_ifs
    · exact zero_le_one
    · exact min_le_left _ _
  flow_nonneg i p := div_nonneg (lp.flow_nonneg i p) (keptMass_pos lp S hq i).le
  unit i := by
    rw [← Finset.sum_div]
    exact div_self (keptMass_pos lp S hq i).ne'
  capacity i v := by
    rw [scaled_load]
    unfold deletedOpening
    split_ifs with hv
    · rw [kept_load_zero lp S i v hv,zero_div]
    · apply le_min
      · exact (div_le_one (keptMass_pos lp S hq i)).mpr (kept_load_le_mass lp S i v)
      · exact (div_le_div_of_nonneg_right (kept_load_le_opening lp S i v)
          (keptMass_pos lp S hq i).le).trans
          (div_le_div_of_nonneg_left (lp.opening_nonneg v)
            (sub_pos.mpr hq) (keptMass_lower lp S i))
  source_buying := lp.source_buying
  source_length := lp.source_length
  target_buying := lp.target_buying
  target_length := lp.target_length

theorem retained_avoids (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) (i : Fin h) (p : P i)
    (hp : p ∈ (deleteResources lp S hq).paths i) :
    Disjoint ((deleteResources lp S hq).path i p).val.support.toFinset S :=
  (Finset.mem_filter.mp hp).2

theorem deleted_opening_zero (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) (v : V) (hv : v ∈ S) :
    (deleteResources lp S hq).opening v = 0 := by
  simp [deleteResources,deletedOpening,hv]

theorem scaled_opening (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) (v : V) :
    (1-removedOpening lp S) * deletedOpening lp S v +
      (if v ∈ S then lp.opening v else 0) ≤ lp.opening v := by
  unfold deletedOpening
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [ite_eq_right hv,add_zero]
    calc
      _ ≤ (1-removedOpening lp S) * (lp.opening v/(1-removedOpening lp S)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_pos.mpr hq).le
      _ = _ := by field_simp [(sub_pos.mpr hq).ne']

theorem removedBuying_le (lp : FinitePathLP G (Fin h) P) (S : Finset V) :
    removedBuying lp S ≤ lp.buyingBudget :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun v _ _ => mul_nonneg (lp.buying_nonneg v) (lp.opening_nonneg v))

theorem deleted_buying (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) :
    (1-removedOpening lp S) * (deleteResources lp S hq).buyingBudget +
      removedBuying lp S ≤ lp.buyingBudget := by
  classical
  have hexpand : removedBuying lp S =
      ∑ v, lp.buying v * (if v ∈ S then lp.opening v else 0) := by
    simp only [mul_ite,mul_zero]
    rw [← Finset.sum_filter]
    simp [removedBuying]
  rw [hexpand]
  change (1-removedOpening lp S) * (∑ v,lp.buying v * deletedOpening lp S v) + _ ≤ _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  convert mul_le_mul_of_nonneg_left (scaled_opening lp S hq v) (lp.buying_nonneg v) using 1 <;> ring

theorem deleted_length (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) (i : Fin h) :
    (1-removedOpening lp S) * (deleteResources lp S hq).fractionalLength i ≤
      lp.fractionalLength i := by
  let A := ∑ p ∈ keptPaths lp S i,lp.flow i p * lp.pathLength i p
  have hA : 0 ≤ A := Finset.sum_nonneg fun p _ =>
    mul_nonneg (lp.flow_nonneg i p) (lp.pathLength_nonneg i p)
  have hAl : A ≤ lp.fractionalLength i :=
    Finset.sum_le_sum_of_subset_of_nonneg (keptPaths_subset lp S i)
      (fun p _ _ => mul_nonneg (lp.flow_nonneg i p) (lp.pathLength_nonneg i p))
  have heq : (deleteResources lp S hq).fractionalLength i = A / keptMass lp S i := by
    change (∑ p ∈ keptPaths lp S i,lp.flow i p / keptMass lp S i * lp.pathLength i p) = _
    dsimp only [A]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [heq]
  calc
    _ ≤ keptMass lp S i * (A / keptMass lp S i) :=
      mul_le_mul_of_nonneg_right (keptMass_lower lp S i)
        (div_nonneg hA (keptMass_pos lp S hq i).le)
    _ = A := by field_simp [(keptMass_pos lp S hq i).ne']
    _ ≤ _ := hAl

theorem deleted_rental (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) :
    (1-removedOpening lp S) * fractionalRental (deleteResources lp S hq) demand ≤
      fractionalRental lp demand := by
  unfold fractionalRental
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  convert mul_le_mul_of_nonneg_left (deleted_length lp S hq i) (hd i) using 1 <;> ring

def objective (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) : ℝ :=
  lp.buyingBudget + fractionalRental lp demand

theorem objective_nonneg (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ)
    (hd : ∀ i,0 ≤ demand i) : 0 ≤ objective lp demand :=
  add_nonneg lp.buyingBudget_nonneg (fractionalRental_nonneg lp demand hd)

theorem deletion_nonincreasing (lp : FinitePathLP G (Fin h) P) (S : Finset V)
    (hq : removedOpening lp S < 1) (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i)
    (hcharge : removedOpening lp S * objective lp demand ≤ removedBuying lp S) :
    objective (deleteResources lp S hq) demand ≤ objective lp demand := by
  have hb := deleted_buying lp S hq
  have hr := deleted_rental lp S hq demand hd
  have hm : (1-removedOpening lp S) * objective (deleteResources lp S hq) demand ≤
      (1-removedOpening lp S) * objective lp demand := by
    unfold objective at hcharge ⊢
    nlinarith
  exact le_of_mul_le_mul_left hm (sub_pos.mpr hq)

end BuyAtBulkTight.Solver.Deletion
