import BuyAtBulkTight.Solver.SequentialDeletionFlow
import BuyAtBulkTight.Solver.SequentialDeletionBuying
import BuyAtBulkTight.Solver.SequentialDeletionRental

set_option autoImplicit false
/-! Actual path and coefficient restriction for bounded-cost preprocessing. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P)

def Admissible (B : ℝ) (i : Fin h) (p : P i) : Prop :=
  ∀ v ∈ S.uses i p, S.buying v ≤ B ∧ S.rental i v ≤ B

abbrev RestrictedPath (B : ℝ) (i : Fin h) := {p : P i // S.Admissible B i p}

def restrictedSystem (B : ℝ) : ResourceSystem R h (S.RestrictedPath B) where
  uses := fun i p => S.uses i p.val
  buying := fun v => if S.buying v ≤ B then S.buying v else 0
  rental := fun i v => if S.rental i v ≤ B then S.rental i v else 0
  buying_nonneg := fun v => by split_ifs; exact S.buying_nonneg v; rfl
  rental_nonneg := fun i v => by split_ifs; exact S.rental_nonneg i v; rfl

def AvoidsAbove (B : ℝ) (f : S.FractionalRouting) : Prop :=
  ∀ i v, B < S.buying v ∨ B < S.rental i v → S.load i (f.flow i) v = 0

theorem inadmissible_mass_zero (B : ℝ) (f : S.FractionalRouting)
    (avoid : S.AvoidsAbove B f) (i : Fin h) (p : P i) (hp : ¬S.Admissible B i p) :
    (f.flow i).mass p = 0 := by
  classical
  unfold Admissible at hp
  push_neg at hp
  obtain ⟨v,hv,hbad⟩ := hp
  have hbad' : B < S.buying v ∨ B < S.rental i v := by
    by_cases hb : S.buying v ≤ B
    · exact Or.inr (hbad hb)
    · exact Or.inl (lt_of_not_ge hb)
  have hl := S.mass_le_load i (f.flow i) p v hv
  rw [avoid i v hbad'] at hl
  exact le_antisymm hl ((f.flow i).nonneg p)

theorem sum_restricted (B : ℝ) (i : Fin h) (g : P i → ℝ)
    (hz : ∀ p, ¬S.Admissible B i p → g p = 0) :
    (∑ p : S.RestrictedPath B i, g p.val) = ∑ p, g p := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (S.Admissible B i)) (by simp) g]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  exact hz p (by simpa using hp)

def restrictFlow (B : ℝ) (f : S.FractionalRouting) (avoid : S.AvoidsAbove B f)
    (i : Fin h) : UnitFlow (S.RestrictedPath B i) where
  mass := fun p => (f.flow i).mass p.val
  nonneg := fun p => (f.flow i).nonneg p.val
  unit := (S.sum_restricted B i (f.flow i).mass
    (S.inadmissible_mass_zero B f avoid i)).trans (f.flow i).unit

theorem restrictFlow_load (B : ℝ) (f : S.FractionalRouting) (avoid : S.AvoidsAbove B f)
    (i : Fin h) (v : R) :
    (S.restrictedSystem B).load i (S.restrictFlow B f avoid i) v = S.load i (f.flow i) v := by
  change (∑ p : S.RestrictedPath B i, if v ∈ S.uses i p.val then (f.flow i).mass p.val else 0) = _
  exact S.sum_restricted B i (fun p => if v ∈ S.uses i p then (f.flow i).mass p else 0) (by
    intro p hp
    simp only [S.inadmissible_mass_zero B f avoid i p hp,ite_self])

def toRestricted (B : ℝ) (f : S.FractionalRouting) (avoid : S.AvoidsAbove B f) :
    (S.restrictedSystem B).FractionalRouting where
  flow := S.restrictFlow B f avoid
  opening := fun v => if S.buying v ≤ B then f.opening v else 0
  opening_nonneg := fun v => by split_ifs; exact f.opening_nonneg v; rfl
  opening_le_one := fun v => by split_ifs; exact f.opening_le_one v; norm_num
  capacity := by
    intro i v
    rw [S.restrictFlow_load]
    split_ifs with hb
    · exact f.capacity i v
    · rw [avoid i v (Or.inl (lt_of_not_ge hb))]

def extendRestrictedFlow (B : ℝ) (f : (S.restrictedSystem B).FractionalRouting)
    (i : Fin h) : UnitFlow (P i) where
  mass := fun p => if hp : S.Admissible B i p then (f.flow i).mass ⟨p,hp⟩ else 0
  nonneg := fun p => by split; exact (f.flow i).nonneg _; rfl
  unit := by
    rw [← S.sum_restricted B i _ (by intro p hp; simp [hp])]
    simpa only [dite_eq_left (Subtype.property _)] using (f.flow i).unit

theorem extendRestrictedFlow_load (B : ℝ) (f : (S.restrictedSystem B).FractionalRouting)
    (i : Fin h) (v : R) :
    S.load i (S.extendRestrictedFlow B f i) v =
      (S.restrictedSystem B).load i (f.flow i) v := by
  unfold load extendRestrictedFlow
  dsimp only
  rw [← S.sum_restricted B i _ (by intro p hp; simp [hp])]
  simp only [dite_eq_left (Subtype.property _)]
  rfl

theorem restricted_load_zero (B : ℝ) (f : (S.restrictedSystem B).FractionalRouting)
    (i : Fin h) (v : R) (hbad : B < S.buying v ∨ B < S.rental i v) :
    (S.restrictedSystem B).load i (f.flow i) v = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  change (if v ∈ S.uses i p.val then (f.flow i).mass p else 0) = 0
  have hn : v ∉ S.uses i p.val := by
    intro hv
    have hc := p.property v hv
    rcases hbad with hb | hr
    · exact not_lt_of_ge hc.1 hb
    · exact not_lt_of_ge hc.2 hr
  simp only [if_neg hn]

def fromRestricted (B : ℝ) (f : (S.restrictedSystem B).FractionalRouting) :
    S.FractionalRouting where
  flow := S.extendRestrictedFlow B f
  opening := fun v => if S.buying v ≤ B then f.opening v else 0
  opening_nonneg := fun v => by split_ifs; exact f.opening_nonneg v; rfl
  opening_le_one := fun v => by split_ifs; exact f.opening_le_one v; norm_num
  capacity := by
    intro i v
    rw [S.extendRestrictedFlow_load]
    split_ifs with hb
    · exact f.capacity i v
    · rw [S.restricted_load_zero B f i v (Or.inl (lt_of_not_ge hb))]

theorem fromRestricted_cost (B : ℝ) (f : (S.restrictedSystem B).FractionalRouting) :
    (S.fromRestricted B f).cost = f.cost := by
  unfold FractionalRouting.cost FractionalRouting.buyingCost FractionalRouting.rentalCost
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro v _
    change S.buying v*(if S.buying v ≤ B then f.opening v else 0) =
      (if S.buying v ≤ B then S.buying v else 0)*f.opening v
    split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro v _
    change S.rental i v*S.load i (S.extendRestrictedFlow B f i) v =
      (if S.rental i v ≤ B then S.rental i v else 0)*(S.restrictedSystem B).load i (f.flow i) v
    rw [S.extendRestrictedFlow_load]
    split_ifs with hc
    · rfl
    · rw [S.restricted_load_zero B f i v (Or.inr (lt_of_not_ge hc))]
      simp

theorem toRestricted_cost_le (B : ℝ) (f : S.FractionalRouting)
    (avoid : S.AvoidsAbove B f) : (S.toRestricted B f avoid).cost ≤ f.cost := by
  unfold FractionalRouting.cost FractionalRouting.buyingCost FractionalRouting.rentalCost
  apply add_le_add
  · apply Finset.sum_le_sum
    intro v _
    change (if S.buying v ≤ B then S.buying v else 0)*
      (if S.buying v ≤ B then f.opening v else 0) ≤ S.buying v*f.opening v
    split_ifs
    · rfl
    · simpa using mul_nonneg (S.buying_nonneg v) (f.opening_nonneg v)
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro v _
    change (if S.rental i v ≤ B then S.rental i v else 0)*
      (S.restrictedSystem B).load i (S.restrictFlow B f avoid i) v ≤ _
    rw [S.restrictFlow_load]
    split_ifs
    · rfl
    · simpa using mul_nonneg (S.rental_nonneg i v) (S.load_nonneg i (f.flow i) v)

theorem restricted_coefficients_bounded (B : ℝ) (hB : 0 ≤ B) :
    (∀ v, (S.restrictedSystem B).buying v ≤ B) ∧
      (∀ i v, (S.restrictedSystem B).rental i v ≤ B) := by
  constructor
  · intro v
    change (if S.buying v ≤ B then S.buying v else 0) ≤ B
    split_ifs with hv
    · exact hv
    · exact hB
  · intro i v
    change (if S.rental i v ≤ B then S.rental i v else 0) ≤ B
    split_ifs with hv
    · exact hv
    · exact hB

theorem restricted_minimum (B : ℝ) (f : S.FractionalRouting)
    (minimum : ∀ g : S.FractionalRouting, f.cost ≤ g.cost)
    (avoid : S.AvoidsAbove B f) :
    (S.toRestricted B f avoid).cost = f.cost ∧
      ∀ g : (S.restrictedSystem B).FractionalRouting, (S.toRestricted B f avoid).cost ≤ g.cost := by
  have hle := S.toRestricted_cost_le B f avoid
  have hge := minimum (S.fromRestricted B (S.toRestricted B f avoid))
  rw [S.fromRestricted_cost] at hge
  have he := le_antisymm hle hge
  refine ⟨he,?_⟩
  intro g
  rw [he,← S.fromRestricted_cost B g]
  exact minimum _

theorem optimal_avoids_above (B : ℝ) (f : S.FractionalRouting)
    (minimum : ∀ g : S.FractionalRouting, f.cost ≤ g.cost) (bound : f.cost ≤ B) :
    S.AvoidsAbove B f := by
  intro i v hv
  rcases hv with hb | hc
  · have hz := S.optimal_buying_opening_zero f minimum v (bound.trans_lt hb)
    have hl := f.capacity i v
    rw [hz] at hl
    exact le_antisymm hl (S.load_nonneg i (f.flow i) v)
  · exact S.optimal_rental_load_zero f minimum i v (bound.trans_lt hc)

theorem restricted_path_nonempty (B : ℝ) (f : S.FractionalRouting)
    (avoid : S.AvoidsAbove B f) (i : Fin h) : Nonempty (S.RestrictedPath B i) := by
  by_contra hn
  have hz : (∑ p, (S.restrictFlow B f avoid i).mass p) = 0 :=
    Finset.sum_eq_zero fun p _ => (hn ⟨p⟩).elim
  have hu := (S.restrictFlow B f avoid i).unit
  rw [hz] at hu
  exact zero_ne_one hu

/-- Simultaneous bounded-cost preprocessing is now derived from optimality,
including all commodity-specific rental deletions. -/
theorem optimum_restriction (B : ℝ) (f : S.FractionalRouting)
    (minimum : ∀ g : S.FractionalRouting, f.cost ≤ g.cost) (bound : f.cost ≤ B) :
    (∀ i, Nonempty (S.RestrictedPath B i)) ∧
      ∃ g : (S.restrictedSystem B).FractionalRouting, g.cost = f.cost ∧
        ∀ other : (S.restrictedSystem B).FractionalRouting, g.cost ≤ other.cost := by
  have avoid := S.optimal_avoids_above B f minimum bound
  exact ⟨S.restricted_path_nonempty B f avoid,
    S.toRestricted B f avoid,S.restricted_minimum B f minimum avoid⟩

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.fromRestricted_cost
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.restricted_minimum
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.optimum_restriction
