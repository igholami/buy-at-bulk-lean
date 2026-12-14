import BuyAtBulkTight.WordRam.PeriodicEventArithmetic

/-! The integer-state scan used after sorting periodic events.  An event
removes its natural decrement before its candidate is compared.  The
implementation carries the current total, so it does not recompute a sum for
each candidate.  The tail-sum description is used only to prove its meaning. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

structure ShiftEvent where
  numerator : ℕ
  denominator : ℕ
  decrement : ℕ
deriving DecidableEq, Repr

def ShiftEvent.shift (event : ShiftEvent) : ℚ := (event.numerator : ℚ) / event.denominator

structure ShiftSample where
  numerator : ℕ
  denominator : ℕ
  mass : ℕ
deriving DecidableEq, Repr

def ShiftSample.shift (sample : ShiftSample) : ℚ := (sample.numerator : ℚ) / sample.denominator

def ShiftSample.cost (sample : ShiftSample) : ℚ := sample.shift * sample.mass / 2 ^ 42

def ShiftEvent.sample (event : ShiftEvent) (mass : ℕ) : ShiftSample :=
  ⟨event.numerator, event.denominator, mass⟩

def eventDropSum (events : List ShiftEvent) : ℕ := (events.map ShiftEvent.decrement).sum

def scanEventSamples (total : ℕ) : List ShiftEvent → List ShiftSample
  | [] => []
  | event :: rest =>
      let next := total - event.decrement
      event.sample next :: scanEventSamples next rest

/-- A mathematical description of each prefix's remaining mass. -/
def tailEventSamples (base : ℕ) : List ShiftEvent → List ShiftSample
  | [] => []
  | event :: rest => event.sample (base + eventDropSum rest) :: tailEventSamples base rest

theorem scanEventSamples_eq (base : ℕ) (events : List ShiftEvent) :
    scanEventSamples (base + eventDropSum events) events = tailEventSamples base events := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    have next : base + eventDropSum (event :: rest) - event.decrement = base + eventDropSum rest := by
      simp only [eventDropSum, List.map_cons, List.sum_cons]
      omega
    simp only [scanEventSamples, next, tailEventSamples, ih]

theorem tailEventSamples_origin (base : ℕ) (events : List ShiftEvent) (sample : ShiftSample)
    (member : sample ∈ tailEventSamples base events) :
    ∃ event ∈ events, sample.numerator = event.numerator ∧ sample.denominator = event.denominator := by
  induction events with
  | nil => simp [tailEventSamples] at member
  | cons event rest ih =>
    rcases List.mem_cons.mp member with equal | member
    · subst sample
      exact ⟨event, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨later, belongs, first, second⟩ := ih member
      exact ⟨later, List.mem_cons_of_mem _ belongs, first, second⟩

theorem tailEventSamples_denominator (base : ℕ) (events : List ShiftEvent)
    (positive : ∀ event ∈ events, 0 < event.denominator) :
    ∀ sample ∈ tailEventSamples base events, 0 < sample.denominator := by
  intro sample member
  obtain ⟨event, belongs, _, denominator⟩ := tailEventSamples_origin base events sample member
  rw [denominator]
  exact positive event belongs

theorem tailEventSamples_mass_le (base : ℕ) (events : List ShiftEvent) :
    ∀ sample ∈ tailEventSamples base events, sample.mass ≤ base + eventDropSum events := by
  induction events with
  | nil => simp [tailEventSamples]
  | cons event rest ih =>
    intro sample member
    have total : eventDropSum (event :: rest) = event.decrement + eventDropSum rest := rfl
    rcases List.mem_cons.mp member with equal | member
    · subst sample
      change base + eventDropSum rest ≤ _
      omega
    · have bound := ih sample member
      omega

def minimumSamples (initial : ShiftSample) : List ShiftSample → ShiftSample
  | [] => initial
  | candidate :: rest => minimumSamples
      (if candidate.numerator * candidate.mass * initial.denominator ≤
          initial.numerator * initial.mass * candidate.denominator then candidate else initial) rest

theorem minimumSamples_spec (initial : ShiftSample) (samples : List ShiftSample)
    (initialPositive : 0 < initial.denominator)
    (positive : ∀ sample ∈ samples, 0 < sample.denominator) :
    (minimumSamples initial samples = initial ∨ minimumSamples initial samples ∈ samples) ∧
      (minimumSamples initial samples).cost ≤ initial.cost ∧
      ∀ sample ∈ samples, (minimumSamples initial samples).cost ≤ sample.cost := by
  induction samples generalizing initial with
  | nil => simp [minimumSamples]
  | cons candidate rest ih =>
    have candidatePositive := positive candidate List.mem_cons_self
    have tailPositive : ∀ sample ∈ rest, 0 < sample.denominator :=
      fun sample member => positive sample (List.mem_cons_of_mem _ member)
    by_cases better : candidate.numerator * candidate.mass * initial.denominator ≤
        initial.numerator * initial.mass * candidate.denominator
    · simp only [minimumSamples, ite_eq_left better]
      obtain ⟨member, first, all⟩ := ih candidate candidatePositive tailPositive
      have comparison : candidate.cost ≤ initial.cost :=
        (fraction_cost_le_iff _ _ _ _ _ _ candidatePositive initialPositive).mpr better
      refine ⟨Or.inr (List.mem_cons.mpr member), first.trans comparison, ?_⟩
      intro sample belongs
      rcases List.mem_cons.mp belongs with rfl | belongs
      · exact first
      · exact all sample belongs
    · simp only [minimumSamples, ite_eq_right better]
      obtain ⟨member, first, all⟩ := ih initial initialPositive tailPositive
      have comparison : initial.cost ≤ candidate.cost :=
        (fraction_cost_le_iff _ _ _ _ _ _ initialPositive candidatePositive).mpr
          (le_of_lt (lt_of_not_ge better))
      refine ⟨member.imp_right (List.mem_cons_of_mem candidate), first, ?_⟩
      intro sample belongs
      rcases List.mem_cons.mp belongs with rfl | belongs
      · exact first.trans comparison
      · exact all sample belongs

def initialShiftSample (base : ℕ) (events : List ShiftEvent) : ShiftSample :=
  ⟨1, 1, base + eventDropSum events⟩

def sweepChoice (base : ℕ) (events : List ShiftEvent) : ShiftSample :=
  minimumSamples (initialShiftSample base events)
    (scanEventSamples (base + eventDropSum events) events)

theorem sweepChoice_spec (base : ℕ) (events : List ShiftEvent)
    (positive : ∀ event ∈ events, 0 < event.denominator) :
    (sweepChoice base events = initialShiftSample base events ∨
      sweepChoice base events ∈ tailEventSamples base events) ∧
      (sweepChoice base events).cost ≤ (initialShiftSample base events).cost ∧
      ∀ sample ∈ tailEventSamples base events, (sweepChoice base events).cost ≤ sample.cost := by
  unfold sweepChoice
  rw [scanEventSamples_eq]
  exact minimumSamples_spec _ _ (by norm_num [initialShiftSample])
    (tailEventSamples_denominator base events positive)

theorem sweepChoice_mass_le (base : ℕ) (events : List ShiftEvent)
    (positive : ∀ event ∈ events, 0 < event.denominator) :
    (sweepChoice base events).mass ≤ base + eventDropSum events := by
  rcases (sweepChoice_spec base events positive).1 with initial | member
  · rw [initial]
    rfl
  · exact tailEventSamples_mass_le base events _ member

def remainingDrops (events : List ShiftEvent) (shift : ℚ) : ℕ :=
  (events.map fun event => if shift < event.shift then event.decrement else 0).sum

def eventStepObjective (base : ℕ) (events : List ShiftEvent) (shift : ℚ) : ℚ :=
  shift * (base + remainingDrops events shift : ℕ) / 2 ^ 42

theorem remainingDrops_le (events : List ShiftEvent) (shift : ℚ) :
    remainingDrops events shift ≤ eventDropSum events := by
  induction events with
  | nil => simp [remainingDrops, eventDropSum]
  | cons event rest ih =>
    simp only [remainingDrops, eventDropSum, List.map_cons, List.sum_cons] at *
    split_ifs <;> omega

theorem remainingDrops_cons (event : ShiftEvent) (rest : List ShiftEvent) (shift : ℚ) :
    remainingDrops (event :: rest) shift =
      (if shift < event.shift then event.decrement else 0) + remainingDrops rest shift := rfl

theorem eventStepObjective_cons (event : ShiftEvent) (rest : List ShiftEvent) (base : ℕ)
    (shift : ℚ) (passed : event.shift ≤ shift) :
    eventStepObjective base (event :: rest) shift = eventStepObjective base rest shift := by
  simp only [eventStepObjective, remainingDrops_cons, ite_eq_right (not_lt_of_ge passed), zero_add]

theorem initialSample_dominates (base : ℕ) (events : List ShiftEvent) :
    eventStepObjective base events 1 ≤ (initialShiftSample base events).cost := by
  have bound := remainingDrops_le events 1
  simp only [eventStepObjective, initialShiftSample, ShiftSample.cost, ShiftSample.shift, Nat.cast_one,
    div_one, one_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left bound base) (by norm_num)

#print axioms scanEventSamples_eq
#print axioms sweepChoice_spec

end BuyAtBulkTight.WordRam
