import BuyAtBulkTight.WordRam.PeriodicShiftCandidates

/-! A computable choice among the finite rational shift candidates.  This
module proves its mathematical result, without asserting a word-RAM cost for
evaluating and comparing the candidate costs. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def minimumFold (score : ℚ → ℚ) (initial : ℚ) : List ℚ → ℚ
  | [] => initial
  | x :: xs => minimumFold score (if score x < score initial then x else initial) xs

theorem minimumFold_spec (score : ℚ → ℚ) (xs : List ℚ) (initial : ℚ) :
    (minimumFold score initial xs = initial ∨ minimumFold score initial xs ∈ xs) ∧
      score (minimumFold score initial xs) ≤ score initial ∧
      ∀ x ∈ xs, score (minimumFold score initial xs) ≤ score x := by
  induction xs generalizing initial with
  | nil => simp [minimumFold]
  | cons x xs ih =>
    by_cases better : score x < score initial
    · simp only [minimumFold, ite_eq_left better]
      obtain ⟨member, first, all⟩ := ih x
      refine ⟨Or.inr (List.mem_cons.mpr member), first.trans better.le, ?_⟩
      intro y belongs
      rcases List.mem_cons.mp belongs with rfl | belongs
      · exact first
      · exact all y belongs
    · simp only [minimumFold, ite_eq_right better]
      obtain ⟨member, first, all⟩ := ih initial
      refine ⟨member.imp_right (List.mem_cons_of_mem x), first, ?_⟩
      intro y belongs
      rcases List.mem_cons.mp belongs with rfl | belongs
      · exact first.trans (le_of_not_gt better)
      · exact all y belongs

def periodicShiftCost {I : Type} [Fintype I] (U weight : I → ℚ) (shift : ℚ) : ℚ :=
  ∑ i, weight i * periodicRound (U i) shift

def choosePeriodicShift {I : Type} [Fintype I] (U weight : I → ℚ) : ℚ :=
  minimumFold (periodicShiftCost U weight) 1 ((shiftCandidates U).sort (· ≤ ·))

theorem choosePeriodicShift_mem {I : Type} [Fintype I] (U weight : I → ℚ) :
    choosePeriodicShift U weight ∈ shiftCandidates U := by
  have member := (minimumFold_spec (periodicShiftCost U weight)
    ((shiftCandidates U).sort (· ≤ ·)) 1).1
  rcases member with equal | member
  · change choosePeriodicShift U weight = 1 at equal
    rw [equal]
    exact shiftCandidates_one U
  · simpa only [Finset.mem_sort, choosePeriodicShift] using member

theorem choosePeriodicShift_minimum {I : Type} [Fintype I] (U weight : I → ℚ)
    (shift : ℚ) (member : shift ∈ shiftCandidates U) :
    periodicShiftCost U weight (choosePeriodicShift U weight) ≤ periodicShiftCost U weight shift := by
  exact (minimumFold_spec (periodicShiftCost U weight)
    ((shiftCandidates U).sort (· ≤ ·)) 1).2.2 shift (by simpa only [Finset.mem_sort] using member)

theorem choosePeriodicShift_good {I : Type} [Fintype I] (U weight : I → ℚ)
    (nonnegative : ∀ i, 0 ≤ U i) (weights : ∀ i, 0 ≤ weight i) :
    1 ≤ choosePeriodicShift U weight ∧ choosePeriodicShift U weight < 8192 ∧
      periodicShiftCost U weight (choosePeriodicShift U weight) ≤
        (45 / 16 : ℚ) * ∑ i, weight i * U i := by
  obtain ⟨shift, member, _, _, good⟩ := exists_good_periodic_shift U (fun i => (weight i : ℝ))
    nonnegative (fun i => by exact_mod_cast weights i)
  have goodRat : periodicShiftCost U weight shift ≤ (45 / 16 : ℚ) * ∑ i, weight i * U i := by
    change (∑ i, weight i * periodicRound (U i) shift) ≤ (45 / 16 : ℚ) * ∑ i, weight i * U i
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact good
  have range := shiftCandidates_bounds U _ (choosePeriodicShift_mem U weight)
  exact ⟨range.1, range.2, (choosePeriodicShift_minimum U weight shift member).trans goodRat⟩

#print axioms choosePeriodicShift_good
#print axioms choosePeriodicShift_minimum

end BuyAtBulkTight.WordRam
