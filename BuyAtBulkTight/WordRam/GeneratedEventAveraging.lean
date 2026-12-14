import BuyAtBulkTight.WordRam.GeneratedPeriodicEvents
import BuyAtBulkTight.WordRam.EventSweepOptimality
import BuyAtBulkTight.WordRam.PeriodicShiftChoice

/-! The bounded event records of every request represent exactly the actual
weighted periodic-rounding objective.  A sorted scan therefore attains the
finite averaging bound, with zero labels and coincident events included. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def periodicEvents {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) : List ShiftEvent :=
  (List.ofFn fun i => requestEvents (d i) (n i)).flatten

def periodicBaseMass {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) : ℕ :=
  ∑ i, requestBaseMass (d i) (n i)

theorem periodicEvents_length {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) :
    (periodicEvents d n).length = 5 * h := by
  simp [periodicEvents, List.length_flatten, List.map_ofFn, List.sum_ofFn, Nat.mul_comm]

theorem requestEvent_mem {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) (i : Fin h) (s : Fin 5) :
    requestEvent (d i) (n i) s ∈ periodicEvents d n := by
  apply List.mem_flatten.mpr
  refine ⟨requestEvents (d i) (n i), List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
  exact List.mem_ofFn.mpr ⟨s, rfl⟩

theorem periodicEvents_origin {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (event : ShiftEvent) (member : event ∈ periodicEvents d n) :
    ∃ i s, event = requestEvent (d i) (n i) s := by
  obtain ⟨block, member, present⟩ := List.mem_flatten.mp member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  obtain ⟨s, equal⟩ := List.mem_ofFn.mp present
  exact ⟨i, s, equal.symm⟩

theorem periodicEvents_drop_sum {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) :
    eventDropSum (periodicEvents d n) = ∑ i, eventDropSum (requestEvents (d i) (n i)) := by
  simp [eventDropSum, periodicEvents, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn]

theorem periodicEvents_remaining {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) (shift : ℚ) :
    remainingDrops (periodicEvents d n) shift =
      ∑ i, remainingDrops (requestEvents (d i) (n i)) shift := by
  simp [remainingDrops, periodicEvents, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn]

theorem periodicEvents_initial_le {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value) :
    periodicBaseMass d n + eventDropSum (periodicEvents d n) ≤
      7 * (∑ i, n i) * 2 ^ 42 := by
  rw [periodicBaseMass, periodicEvents_drop_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i, 7 * n i * 2 ^ 42 := Finset.sum_le_sum (fun i _ =>
      requestEvents_initial_le (d i) (bits i) (positive i) (n i))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem periodicEvents_actual {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (shift : ℚ) (lower : 1 ≤ shift) (upper : shift < 8192) :
    eventStepObjective (periodicBaseMass d n) (periodicEvents d n) shift =
      ∑ i, (d i).value * periodicRound ((n i : ℚ) / (d i).value) shift := by
  have identity : eventStepObjective (periodicBaseMass d n) (periodicEvents d n) shift =
      ∑ i, eventStepObjective (requestBaseMass (d i) (n i)) (requestEvents (d i) (n i)) shift := by
    simp only [eventStepObjective, periodicBaseMass, periodicEvents_remaining,
      ← Finset.sum_add_distrib, Nat.cast_sum, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [identity]
  apply Finset.sum_congr rfl
  intro i _
  exact requestEvents_actual (d i) (bits i) (positive i) (n i) shift lower upper

theorem eventStepObjective_perm (base : ℕ) (events other : List ShiftEvent)
    (permutation : events.Perm other) (shift : ℚ) :
    eventStepObjective base events shift = eventStepObjective base other shift := by
  have equal := (permutation.map (fun event => if shift < event.shift then event.decrement else 0)).sum_eq
  unfold eventStepObjective remainingDrops
  rw [equal]

theorem periodicEvents_candidate {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (shift : ℚ) (member : shift ∈ shiftCandidates (fun i => (n i : ℚ) / (d i).value)) :
    shift = 1 ∨ ∃ event ∈ periodicEvents d n, event.shift = shift := by
  rcases Finset.mem_insert.mp member with equal | member
  · exact Or.inl equal
  · obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp member
    by_cases zero : n i = 0
    · left
      simp [averagingEvent, zero]
    · right
      have numerator := Nat.pos_of_ne_zero zero
      have labelPositive : (0 : ℚ) < n i / (d i).value :=
        div_pos (by exact_mod_cast numerator) (positive i)
      refine ⟨requestEvent (d i) (n i) (cycleOffset ((n i : ℚ) / (d i).value) s),
        requestEvent_mem d n i _, ?_⟩
      rw [requestEvent_cycle (d i) (bits i) (positive i) (n i) numerator]
      simp only [averagingEvent, ite_eq_left labelPositive]

/-- This interface accepts the exact output contract of any verified sorter:
the original generated records, only permuted into nondecreasing event order. -/
theorem periodicSweep_good {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (events : List ShiftEvent) (permutation : events.Perm (periodicEvents d n))
    (sorted : events.Pairwise (fun first second => first.shift ≤ second.shift)) :
    let shift := (sweepChoice (periodicBaseMass d n) events).shift
    1 ≤ shift ∧ shift < 8192 ∧
      (∑ i, (d i).value * periodicRound ((n i : ℚ) / (d i).value) shift) ≤
        (45 / 16 : ℚ) * ∑ i, (n i : ℚ) := by
  let U := fun i : Fin h => (n i : ℚ) / (d i).value
  let weight := fun i : Fin h => (d i).value
  have bounds (event : ShiftEvent) (member : event ∈ events) :
      0 < event.denominator ∧ 1 ≤ event.shift ∧ event.shift < 8192 := by
    obtain ⟨i, s, rfl⟩ := periodicEvents_origin d n event (permutation.mem_iff.mp member)
    have bound := requestEvent_bounds (d i) (bits i) (positive i) (n i) s
    exact ⟨bound.2.1, bound.2.2.2.1, bound.2.2.2.2⟩
  have chosen := sweepChoice_shift_mem (periodicBaseMass d n) events (fun event member => (bounds event member).1)
  have range : 1 ≤ (sweepChoice (periodicBaseMass d n) events).shift ∧
      (sweepChoice (periodicBaseMass d n) events).shift < 8192 := by
    rcases chosen with equal | ⟨event, member, equal⟩
    · rw [equal]; norm_num
    · rw [equal]; exact (bounds event member).2
  have good := choosePeriodicShift_good U weight
    (fun i => div_nonneg (Nat.cast_nonneg _) (positive i).le) (fun i => (positive i).le)
  have candidate := periodicEvents_candidate d n bits positive _ (choosePeriodicShift_mem U weight)
  have candidate' : choosePeriodicShift U weight = 1 ∨
      ∃ event ∈ events, event.shift = choosePeriodicShift U weight := by
    rcases candidate with equal | ⟨event, member, equal⟩
    · exact Or.inl equal
    · exact Or.inr ⟨event, permutation.mem_iff.mpr member, equal⟩
  have minimum := sweepChoice_minimum (periodicBaseMass d n) events
    (fun event member => (bounds event member).1) sorted
    (fun event member => (bounds event member).2.1) _ candidate'
  rw [eventStepObjective_perm _ _ _ permutation,
    periodicEvents_actual d n bits positive _ range.1 range.2,
    eventStepObjective_perm _ _ _ permutation,
    periodicEvents_actual d n bits positive _ good.1 good.2.1] at minimum
  have numeratorIdentity : ∑ i, weight i * U i = ∑ i, (n i : ℚ) := by
    apply Finset.sum_congr rfl
    intro i _
    exact mul_div_cancel₀ _ (positive i).ne'
  rw [numeratorIdentity] at good
  exact ⟨range.1, range.2, minimum.trans good.2.2⟩

#print axioms periodicEvents_actual
#print axioms periodicSweep_good

end BuyAtBulkTight.WordRam
