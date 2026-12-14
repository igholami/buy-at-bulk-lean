import BuyAtBulkTight.Spanner.MergeEvents

/-! Multiple surviving plans, with an explicit assignment of every
incoming packet to exactly one output packet. -/
noncomputable section
namespace BuyAtBulkTight.Tradeoff
open BuyAtBulkTight.Spanner
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def bulkMerge (g : ℝ) (mass : ι → ℝ) : Prop :=
  g * mass (Meeting.winner mass) ≤ Meeting.total mass

def survivors (g : ℝ) (mass : ι → ℝ) : Finset ι := by
  classical
  exact if bulkMerge g mass then {Meeting.winner mass}
  else Finset.univ.filter (fun i => mass (Meeting.winner mass) / g < mass i)

def destination (g : ℝ) (mass : ι → ℝ) (i : ι) : ι :=
  if i ∈ survivors g mass then i else Meeting.winner mass

def assigned (g : ℝ) (mass : ι → ℝ) (j : ι) : Finset ι :=
  Finset.univ.filter (fun i => destination g mass i = j)

def mergedMass (g : ℝ) (mass : ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ assigned g mass j, mass i

def loss (g : ℝ) (mass : ι → ℝ) (i : ι) : ℕ :=
  if destination g mass i = i then 0 else 1

theorem winner_survives (g : ℝ) (hg : 1 < g) (mass : ι → ℝ)
    (hm : ∀ i, 0 < mass i) : Meeting.winner mass ∈ survivors g mass := by
  unfold survivors
  split_ifs
  · exact Finset.mem_singleton_self _
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (div_lt_iff₀ (by linarith : 0 < g)).mpr ?_⟩
    have hw := hm (Meeting.winner mass)
    nlinarith

theorem destination_survives (g : ℝ) (hg : 1 < g) (mass : ι → ℝ)
    (hm : ∀ i, 0 < mass i) (i : ι) : destination g mass i ∈ survivors g mass := by
  unfold destination
  split_ifs with hi
  · exact hi
  · exact winner_survives g hg mass hm

theorem survivor_fixed (g : ℝ) (mass : ι → ℝ) (j : ι) (hj : j ∈ survivors g mass) :
    destination g mass j = j := by simp [destination, hj]

theorem assigned_self (g : ℝ) (mass : ι → ℝ) (j : ι) (hj : j ∈ survivors g mass) :
    j ∈ assigned g mass j := by simp [assigned, survivor_fixed g mass j hj]

theorem incoming_assigned (g : ℝ) (mass : ι → ℝ) (i : ι) :
    i ∈ assigned g mass (destination g mass i) := by simp [assigned]

theorem assigned_disjoint (g : ℝ) (mass : ι → ℝ) {j k : ι} (hjk : j ≠ k) :
    Disjoint (assigned g mass j) (assigned g mass k) := by
  apply Finset.disjoint_left.mpr
  intro i hj hk
  exact hjk ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2)

theorem mass_nondecreasing (g : ℝ) (mass : ι → ℝ) (hm : ∀ i, 0 ≤ mass i) (i : ι) :
    mass i ≤ mergedMass g mass (destination g mass i) :=
  Finset.single_le_sum (fun j _ => hm j) (incoming_assigned g mass i)

theorem survivor_mass (g : ℝ) (mass : ι → ℝ) (hm : ∀ i, 0 ≤ mass i)
    (j : ι) (hj : j ∈ survivors g mass) : mass j ≤ mergedMass g mass j :=
  Finset.single_le_sum (fun i _ => hm i) (assigned_self g mass j hj)

theorem mass_conservation (g : ℝ) (hg : 1 < g) (mass : ι → ℝ) (hm : ∀ i, 0 < mass i) :
    (∑ j ∈ survivors g mass, mergedMass g mass j) = Meeting.total mass := by
  classical
  simp only [mergedMass, assigned, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [destination_survives g hg mass hm i, eq_comm]

theorem assigned_sum {M : Type*} [AddCommMonoid M] (g : ℝ) (hg : 1 < g)
    (mass : ι → ℝ) (hm : ∀ i, 0 < mass i) (value : ι → M) :
    (∑ j ∈ survivors g mass, ∑ i ∈ assigned g mass j, value i) = ∑ i, value i := by
  classical
  simp only [assigned, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [destination_survives g hg mass hm i, eq_comm]

theorem bulk_destination (g : ℝ) (mass : ι → ℝ) (hbulk : bulkMerge g mass) (i : ι) :
    destination g mass i = Meeting.winner mass := by
  simp only [destination, survivors, if_pos hbulk, Finset.mem_singleton]
  split_ifs with hi
  · exact hi
  · rfl

theorem bulk_mass (g : ℝ) (mass : ι → ℝ) (hbulk : bulkMerge g mass) :
    mergedMass g mass (Meeting.winner mass) = Meeting.total mass := by
  simp [mergedMass, assigned, bulk_destination g mass hbulk, Meeting.total]

theorem lost_to_winner (g : ℝ) (mass : ι → ℝ) (i : ι)
    (hlost : destination g mass i ≠ i) : destination g mass i = Meeting.winner mass := by
  unfold destination
  split_ifs with hi
  · exact False.elim (hlost (survivor_fixed g mass i hi))
  · rfl

theorem losing_mass_growth (g : ℝ) (hg : 1 < g) (mass : ι → ℝ)
    (hm : ∀ i, 0 < mass i) (i : ι) (hlost : destination g mass i ≠ i) :
    g * mass i ≤ mergedMass g mass (destination g mass i) := by
  by_cases hbulk : bulkMerge g mass
  · rw [bulk_destination g mass hbulk i, bulk_mass g mass hbulk]
    exact (mul_le_mul_of_nonneg_left (Meeting.le_winner mass i) (by linarith)).trans hbulk
  · have hsmall : mass i ≤ mass (Meeting.winner mass) / g := by
      by_contra hn
      have hi : i ∈ survivors g mass := by
        simp only [survivors, if_neg hbulk, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_not_ge hn
      exact hlost (survivor_fixed g mass i hi)
    have hscaled := (le_div_iff₀ (by linarith : 0 < g)).mp hsmall
    rw [lost_to_winner g mass i hlost]
    have hscaled' : g * mass i ≤ mass (Meeting.winner mass) := by simpa [mul_comm] using hscaled
    exact hscaled'.trans
      (survivor_mass g mass (fun j => (hm j).le) _ (winner_survives g hg mass hm))

theorem local_growth (g : ℝ) (hg : 1 < g) (mass : ι → ℝ)
    (hm : ∀ i, 0 < mass i) (i : ι) :
    g ^ loss g mass i * mass i ≤ mergedMass g mass (destination g mass i) := by
  by_cases hi : destination g mass i = i
  · simpa [loss, hi] using mass_nondecreasing g mass (fun j => (hm j).le) i
  · simpa [loss, hi] using losing_mass_growth g hg mass hm i hi

/-- The strict retention threshold leaves fewer than `g²` origins. -/
theorem survivors_card_lt (g : ℝ) (hg : 1 < g) (mass : ι → ℝ) (hm : ∀ i, 0 < mass i) :
    ((survivors g mass).card : ℝ) < g ^ 2 := by
  by_cases hbulk : bulkMerge g mass
  · simp only [survivors, if_pos hbulk, Finset.card_singleton, Nat.cast_one]
    nlinarith
  · have hwin := winner_survives g hg mass hm
    have hstrict : ∀ j ∈ survivors g mass, mass (Meeting.winner mass) / g < mass j := by
      intro j hj
      simpa only [survivors, if_neg hbulk, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    have hsum : ((survivors g mass).card : ℝ) * (mass (Meeting.winner mass) / g) <
        ∑ j ∈ survivors g mass, mass j := by
      calc
        _ = ∑ _j ∈ survivors g mass, mass (Meeting.winner mass) / g := by simp
        _ < _ := Finset.sum_lt_sum (fun j hj => (hstrict j hj).le)
          ⟨Meeting.winner mass, hwin, hstrict _ hwin⟩
    have hsub : (∑ j ∈ survivors g mass, mass j) ≤ Meeting.total mass :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hm j).le)
    have htotal : Meeting.total mass < g * mass (Meeting.winner mass) := lt_of_not_ge hbulk
    have hscaled := mul_lt_mul_of_pos_right (hsum.trans_le hsub |>.trans htotal) (by linarith : 0 < g)
    have hcancel : mass (Meeting.winner mass) / g * g = mass (Meeting.winner mass) :=
      div_mul_cancel₀ _ (by linarith)
    have hw := hm (Meeting.winner mass)
    by_contra hn
    have hge := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hw.le
    nlinarith

theorem survivor_purchase_bound (g : ℝ) (hg : 1 < g) (mass : ι → ℝ)
    (hm : ∀ i, 0 < mass i) (price : ι → ℝ) (activity : ℝ) (ha : 0 ≤ activity)
    (haffordable : ∀ j ∈ survivors g mass, price j ≤ activity) :
    (∑ j ∈ survivors g mass, price j) ≤ g ^ 2 * activity := by
  calc
    _ ≤ ∑ _j ∈ survivors g mass, activity := Finset.sum_le_sum haffordable
    _ = ((survivors g mass).card : ℝ) * activity := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (survivors_card_lt g hg mass hm).le ha

end BuyAtBulkTight.Tradeoff
