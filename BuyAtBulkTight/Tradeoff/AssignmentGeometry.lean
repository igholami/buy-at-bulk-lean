import BuyAtBulkTight.Tradeoff.Grouping
import BuyAtBulkTight.Tradeoff.Growth

/-! Each retained subfamily has the prescribed surviving packet as its
strict largest member. These facts connect the actual grouping to the
local growth invariant used by the concrete packet routing. -/
noncomputable section
namespace BuyAtBulkTight.Tradeoff
open BuyAtBulkTight.Spanner
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem assigned_strict_largest (g : ℝ) (hg : 1 < g) (mass : ι → ℝ)
    (hm : ∀ i, 0 < mass i) (hbulk : ¬bulkMerge g mass)
    (j : ι) (hj : j ∈ survivors g mass) (i : ι) (hi : i ∈ assigned g mass j)
    (hne : i ≠ j) : mass i < mass j := by
  have hd : destination g mass i = j := (Finset.mem_filter.mp hi).2
  have hlost : destination g mass i ≠ i := by rw [hd]; exact Ne.symm hne
  have hjwin : j = Meeting.winner mass := hd.symm.trans (lost_to_winner g mass i hlost)
  have hnot : i ∉ survivors g mass := by
    intro hs
    exact hne ((survivor_fixed g mass i hs).symm.trans hd)
  have hsmall : mass i ≤ mass (Meeting.winner mass) / g := by
    by_contra hn
    apply hnot
    simp only [survivors, if_neg hbulk, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_not_ge hn
  rw [hjwin]
  apply hsmall.trans_lt
  apply (div_lt_iff₀ (by linarith : 0 < g)).mpr
  have hw := hm (Meeting.winner mass)
  nlinarith

theorem assigned_winner_value (g : ℝ) (hg : 1 < g) (mass : ι → ℝ)
    (hm : ∀ i, 0 < mass i) (hbulk : ¬bulkMerge g mass)
    (j : ι) (hj : j ∈ survivors g mass) :
    (enumerate (assigned g mass j) ⟨j, assigned_self g mass j hj⟩
      (Meeting.winner (fun a => mass
        (enumerate (assigned g mass j) ⟨j, assigned_self g mass j hj⟩ a).val))).val = j := by
  let E := enumerate (assigned g mass j) ⟨j, assigned_self g mass j hj⟩
  let localMass := fun a => mass (E a).val
  let anchor := E.symm ⟨j, assigned_self g mass j hj⟩
  have hanchor : (E anchor).val = j := by simp [anchor]
  change (E (Meeting.winner localMass)).val = j
  by_contra hn
  have hstrict := assigned_strict_largest g hg mass hm hbulk j hj
    (E (Meeting.winner localMass)).val (E (Meeting.winner localMass)).property hn
  have hmax := Meeting.le_winner localMass anchor
  change mass (E anchor).val ≤ mass (E (Meeting.winner localMass)).val at hmax
  rw [hanchor] at hmax
  exact (not_lt_of_ge hmax) hstrict

theorem assigned_local_growth (g : ℝ) (hg : 1 < g) (mass : ι → ℝ)
    (hm : ∀ i, 0 < mass i) (j : ι) (hj : j ∈ survivors g mass)
    (a : Fin ((assigned g mass j).card - 1 + 1))
    (hcharged : 0 < Meeting.originCharge g
      (fun b => mass (enumerate (assigned g mass j) ⟨j, assigned_self g mass j hj⟩ b).val) a) :
    g * mass (enumerate (assigned g mass j) ⟨j, assigned_self g mass j hj⟩ a).val ≤
      ∑ b, mass (enumerate (assigned g mass j) ⟨j, assigned_self g mass j hj⟩ b).val := by
  let E := enumerate (assigned g mass j) ⟨j, assigned_self g mass j hj⟩
  let localMass := fun b => mass (E b).val
  have hsum : (∑ b, localMass b) = mergedMass g mass j := sum_enumerate _ _ mass
  change g * localMass a ≤ _
  rw [hsum]
  by_cases hrestart : g * localMass (Meeting.winner localMass) ≤ Meeting.total localMass
  · have h := (mul_le_mul_of_nonneg_left (Meeting.le_winner localMass a) (by linarith : 0 ≤ g)).trans hrestart
    exact h.trans_eq hsum
  · have ha : a ≠ Meeting.winner localMass := by
      intro heq
      change 0 < Meeting.originCharge g localMass a at hcharged
      simp [Meeting.originCharge, hrestart, heq] at hcharged
    by_cases hbulk : bulkMerge g mass
    · have hjwin : j = Meeting.winner mass := by
        simpa only [survivors, if_pos hbulk, Finset.mem_singleton] using hj
      rw [hjwin, bulk_mass g mass hbulk]
      exact (mul_le_mul_of_nonneg_left (Meeting.le_winner mass (E a).val)
        (by linarith : 0 ≤ g)).trans hbulk
    · have hwin : (E (Meeting.winner localMass)).val = j := assigned_winner_value g hg mass hm hbulk j hj
      have hai : (E a).val ≠ j := by
        intro heq
        apply ha
        apply E.injective
        exact Subtype.ext (heq.trans hwin.symm)
      have hd : destination g mass (E a).val = j := (Finset.mem_filter.mp (E a).property).2
      have hlost : destination g mass (E a).val ≠ (E a).val := by rw [hd]; exact Ne.symm hai
      have h := losing_mass_growth g hg mass hm (E a).val hlost
      rw [hd] at h
      exact h

end BuyAtBulkTight.Tradeoff
