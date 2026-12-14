import BuyAtBulkTight.WordRam.EventSweepSelection

/-! Correctness of the sorted-event scan, including simultaneous events.
Every partially processed tie overestimates that shift's actual objective;
the final occurrence of the tie has the exact objective.  Consequently the
minimum recorded by the scan is an actual best candidate. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

theorem tailEventSamples_shift (base : ℕ) (events : List ShiftEvent) (sample : ShiftSample)
    (member : sample ∈ tailEventSamples base events) :
    ∃ event ∈ events, sample.shift = event.shift := by
  obtain ⟨event, belongs, first, second⟩ := tailEventSamples_origin base events sample member
  exact ⟨event, belongs, by simp only [ShiftSample.shift, ShiftEvent.shift, first, second]⟩

theorem sorted_sample_dominates (base : ℕ) (events : List ShiftEvent)
    (sorted : events.Pairwise (fun first second => first.shift ≤ second.shift))
    (sample : ShiftSample) (member : sample ∈ tailEventSamples base events) :
    eventStepObjective base events sample.shift ≤ sample.cost := by
  induction events with
  | nil => simp [tailEventSamples] at member
  | cons event rest ih =>
    have order := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp member with equal | member
    · subst sample
      change eventStepObjective base (event :: rest) event.shift ≤
        event.shift * (base + eventDropSum rest : ℕ) / 2 ^ 42
      rw [eventStepObjective_cons event rest base event.shift le_rfl]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by unfold ShiftEvent.shift; positivity)
      exact_mod_cast Nat.add_le_add_left (remainingDrops_le rest event.shift) base
    · have bound := ih order.2 member
      obtain ⟨later, belongs, identity⟩ := tailEventSamples_shift base rest sample member
      have passed : event.shift ≤ sample.shift := by rw [identity]; exact order.1 later belongs
      rw [eventStepObjective_cons event rest base sample.shift passed]
      exact bound

theorem remainingDrops_eq_sum (events : List ShiftEvent) (shift : ℚ)
    (future : ∀ event ∈ events, shift < event.shift) : remainingDrops events shift = eventDropSum events := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    rw [remainingDrops_cons, ite_eq_left (future event List.mem_cons_self),
      ih (fun later belongs => future later (List.mem_cons_of_mem _ belongs))]
    rfl

theorem exists_exact_event_sample (base : ℕ) (events : List ShiftEvent)
    (sorted : events.Pairwise (fun first second => first.shift ≤ second.shift))
    (shift : ℚ) (present : ∃ event ∈ events, event.shift = shift) :
    ∃ sample ∈ tailEventSamples base events, sample.shift = shift ∧
      sample.cost = eventStepObjective base events shift := by
  induction events with
  | nil => simp at present
  | cons event rest ih =>
    have order := List.pairwise_cons.mp sorted
    by_cases later : ∃ next ∈ rest, next.shift = shift
    · obtain ⟨sample, belongs, atShift, exactCost⟩ := ih order.2 later
      obtain ⟨next, nextBelongs, nextShift⟩ := later
      have passed : event.shift ≤ shift := by rw [← nextShift]; exact order.1 next nextBelongs
      refine ⟨sample, List.mem_cons_of_mem _ belongs, atShift, ?_⟩
      rw [eventStepObjective_cons event rest base shift passed]
      exact exactCost
    · have current : event.shift = shift := by
        obtain ⟨next, belongs, equal⟩ := present
        rcases List.mem_cons.mp belongs with rfl | belongs
        · exact equal
        · exact False.elim (later ⟨next, belongs, equal⟩)
      have future : ∀ next ∈ rest, shift < next.shift := by
        intro next belongs
        have weak : shift ≤ next.shift := by rw [← current]; exact order.1 next belongs
        have different : next.shift ≠ shift := by intro equal; exact later ⟨next, belongs, equal⟩
        exact lt_of_le_of_ne weak different.symm
      refine ⟨event.sample (base + eventDropSum rest), List.mem_cons_self, current, ?_⟩
      change event.shift * (base + eventDropSum rest : ℕ) / 2 ^ 42 = _
      rw [current, eventStepObjective_cons event rest base shift current.le]
      simp only [eventStepObjective, remainingDrops_eq_sum rest shift future]

theorem sweepChoice_shift_mem (base : ℕ) (events : List ShiftEvent)
    (positive : ∀ event ∈ events, 0 < event.denominator) :
    (sweepChoice base events).shift = 1 ∨
      ∃ event ∈ events, (sweepChoice base events).shift = event.shift := by
  rcases (sweepChoice_spec base events positive).1 with initial | member
  · left
    simp only [initial, initialShiftSample, ShiftSample.shift, Nat.cast_one, div_one]
  · exact Or.inr (tailEventSamples_shift base events _ member)

theorem sweepChoice_actual_le_recorded (base : ℕ) (events : List ShiftEvent)
    (positive : ∀ event ∈ events, 0 < event.denominator)
    (sorted : events.Pairwise (fun first second => first.shift ≤ second.shift)) :
    eventStepObjective base events (sweepChoice base events).shift ≤ (sweepChoice base events).cost := by
  rcases (sweepChoice_spec base events positive).1 with initial | member
  · rw [initial]
    simpa only [initialShiftSample, ShiftSample.shift, Nat.cast_one, div_one] using
      initialSample_dominates base events
  · exact sorted_sample_dominates base events sorted _ member

theorem sweepChoice_recorded_le_candidate (base : ℕ) (events : List ShiftEvent)
    (positive : ∀ event ∈ events, 0 < event.denominator)
    (sorted : events.Pairwise (fun first second => first.shift ≤ second.shift))
    (lower : ∀ event ∈ events, 1 ≤ event.shift) (shift : ℚ)
    (candidate : shift = 1 ∨ ∃ event ∈ events, event.shift = shift) :
    (sweepChoice base events).cost ≤ eventStepObjective base events shift := by
  have best := sweepChoice_spec base events positive
  rcases candidate with rfl | present
  · by_cases present : ∃ event ∈ events, event.shift = 1
    · obtain ⟨sample, member, _, exactCost⟩ := exists_exact_event_sample base events sorted 1 present
      exact (best.2.2 sample member).trans_eq exactCost
    · have future : ∀ event ∈ events, 1 < event.shift := by
        intro event member
        exact lt_of_le_of_ne (lower event member) (by intro equal; exact present ⟨event, member, equal.symm⟩)
      have exactCost : (initialShiftSample base events).cost = eventStepObjective base events 1 := by
        simp only [initialShiftSample, ShiftSample.cost, ShiftSample.shift, Nat.cast_one, div_one,
          eventStepObjective, remainingDrops_eq_sum events 1 future]
      exact best.2.1.trans_eq exactCost
  · obtain ⟨sample, member, _, exactCost⟩ := exists_exact_event_sample base events sorted shift present
    exact (best.2.2 sample member).trans_eq exactCost

/-- The scan chooses a best actual shift, not merely a best intermediate
state.  No hypothesis excludes equal shifts from different requests. -/
theorem sweepChoice_minimum (base : ℕ) (events : List ShiftEvent)
    (positive : ∀ event ∈ events, 0 < event.denominator)
    (sorted : events.Pairwise (fun first second => first.shift ≤ second.shift))
    (lower : ∀ event ∈ events, 1 ≤ event.shift) (shift : ℚ)
    (candidate : shift = 1 ∨ ∃ event ∈ events, event.shift = shift) :
    eventStepObjective base events (sweepChoice base events).shift ≤ eventStepObjective base events shift :=
  (sweepChoice_actual_le_recorded base events positive sorted).trans
    (sweepChoice_recorded_le_candidate base events positive sorted lower shift candidate)

#print axioms exists_exact_event_sample
#print axioms sweepChoice_minimum

end BuyAtBulkTight.WordRam
