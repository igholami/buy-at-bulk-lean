import BuyAtBulkTight.Solver.ResourceDeletion

set_option autoImplicit false

/-! Safe simultaneous removal of every resource priced above a valid upper
bound. The new fractional paths and capped openings are actually constructed. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Deletion
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

def expensiveResources (lp : FinitePathLP G (Fin h) P) (threshold : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => threshold < lp.buying v)

@[simp] theorem mem_expensiveResources (lp : FinitePathLP G (Fin h) P)
    (threshold : ℝ) (v : V) :
    v ∈ expensiveResources lp threshold ↔ threshold < lp.buying v := by
  classical
  simp [expensiveResources]

theorem expensive_charge (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (threshold : ℝ) (hbound : objective lp demand ≤ threshold) :
    removedOpening lp (expensiveResources lp threshold) * objective lp demand ≤
      removedBuying lp (expensiveResources lp threshold) := by
  unfold removedOpening removedBuying
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v hv
  have hb := hbound.trans ((mem_expensiveResources lp threshold v).mp hv).le
  have hmul := mul_le_mul_of_nonneg_right hb (lp.opening_nonneg v)
  nlinarith

theorem expensive_opening_lt_one (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) (threshold : ℝ)
    (hbound : objective lp demand ≤ threshold) :
    removedOpening lp (expensiveResources lp threshold) < 1 := by
  let S := expensiveResources lp threshold
  change removedOpening lp S < 1
  have hqnon := removedOpening_nonneg lp S
  have htnon : 0 ≤ threshold := (objective_nonneg lp demand hd).trans hbound
  by_cases hz : removedOpening lp S = 0
  · simpa only [hz] using (zero_lt_one : (0:ℝ)<1)
  have hqpos : 0 < removedOpening lp S := by
    rcases eq_or_lt_of_le hqnon with he | hpos
    · exact False.elim (hz he.symm)
    · exact hpos
  obtain ⟨v,hv,hvpos⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun v (_ : v ∈ S) => lp.opening_nonneg v)).mp hqpos
  have hstrict : threshold * removedOpening lp S < removedBuying lp S := by
    unfold removedOpening removedBuying
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro u hu
      exact mul_le_mul_of_nonneg_right
        ((mem_expensiveResources lp threshold u).mp hu).le (lp.opening_nonneg u)
    · exact ⟨v,hv,mul_lt_mul_of_pos_right ((mem_expensiveResources lp threshold v).mp hv) hvpos⟩
  have hcost : removedBuying lp S ≤ threshold :=
    (removedBuying_le lp S).trans
      ((le_add_of_nonneg_right (fractionalRental_nonneg lp demand hd)).trans hbound)
  by_contra hn
  have hqge : 1 ≤ removedOpening lp S := le_of_not_gt hn
  have hp := mul_nonneg htnon (sub_nonneg.mpr hqge)
  nlinarith

def removeExpensive (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) (threshold : ℝ)
    (hbound : objective lp demand ≤ threshold) : FinitePathLP G (Fin h) P :=
  deleteResources lp (expensiveResources lp threshold)
    (expensive_opening_lt_one lp demand hd threshold hbound)

theorem removeExpensive_objective (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) (threshold : ℝ)
    (hbound : objective lp demand ≤ threshold) :
    objective (removeExpensive lp demand hd threshold hbound) demand ≤ objective lp demand :=
  deletion_nonincreasing lp _ _ demand hd (expensive_charge lp demand threshold hbound)

theorem removeExpensive_opening_zero (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) (threshold : ℝ)
    (hbound : objective lp demand ≤ threshold) (v : V) (hv : threshold < lp.buying v) :
    (removeExpensive lp demand hd threshold hbound).opening v = 0 :=
  deleted_opening_zero lp _ _ v ((mem_expensiveResources lp threshold v).mpr hv)

theorem removeExpensive_path_prices (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) (threshold : ℝ)
    (hbound : objective lp demand ≤ threshold) (i : Fin h) (p : P i)
    (hp : p ∈ (removeExpensive lp demand hd threshold hbound).paths i)
    (v : V) (hv : v ∈ (lp.path i p).val.support) : lp.buying v ≤ threshold := by
  have dis := retained_avoids lp (expensiveResources lp threshold)
    (expensive_opening_lt_one lp demand hd threshold hbound) i p hp
  by_contra hn
  exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr hv)
    ((mem_expensiveResources lp threshold v).mpr (lt_of_not_ge hn))

#print axioms removeExpensive_objective
#print axioms removeExpensive_path_prices

end BuyAtBulkTight.Solver.Deletion
