import BuyAtBulkTight.Solver.SequentialExecution

/-! The actual sequential states keep every zero-buying coordinate at the
initial grid spacing. Their opening state is therefore represented exactly
by its restriction to the positive-buying resources. The oracle and stored
path flows are unchanged; this file makes no arithmetic running-time claim. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
attribute [local instance] Classical.propDecidable

theorem update_zero {M : ℕ} (hM : 0 < M) (eta : ℝ) {x : ℝ}
    (grid : OnGrid M x) : update M eta x 0 = x := by
  simpa only [update, mul_zero, add_zero, mul_one] using gridRound_eq hM grid

theorem discount_spacing (c : Parameters) :
    discount c.denominator c.eta (spacing c.denominator) = spacing c.denominator := by
  apply le_antisymm
  · exact discount_le c.positive c.eta_pos.le (spacing_pos c.positive).le
      ⟨1, by simp [spacing]⟩
  · exact discount_lower c.positive c.eta_lt_one (spacing_pos c.positive)

namespace GridOpening

@[ext] theorem ext {R : Type} {c : Parameters} {x y : GridOpening R c}
    (values : ∀ v, x.value v = y.value v) : x = y := by
  cases x with
  | mk xv xg xl xu =>
    cases y with
    | mk yv yg yl yu =>
      have equal : xv = yv := funext values
      cases equal
      rfl

end GridOpening

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

namespace ResourceSystem
variable (S : ResourceSystem R h P)

theorem ExcessResponse.price_eq_zero_of_buying_eq_zero {i : Fin h} {x : R → ℝ}
    (answer : S.ExcessResponse i x) (v : R) (zero : S.buying v = 0) :
    answer.price v = 0 :=
  le_antisymm ((answer.price_le v).trans_eq zero) (answer.price_nonneg v)

variable (c : Parameters) (oracle : S.ExcessOracle c.denominator)

theorem advance_value_of_buying_eq_zero (i : Fin h) (x : GridOpening R c)
    (answer : S.ExcessResponse i x.value) (v : R) (zero : S.buying v = 0) :
    (S.advance c i x answer).value v = x.value v := by
  change update c.denominator c.eta (x.value v) (answer.price v / S.buying v) = _
  rw [ExcessResponse.price_eq_zero_of_buying_eq_zero S answer v zero, zero_div]
  exact update_zero c.positive c.eta (x.grid v)

theorem nextOpening_value_of_buying_eq_zero (i : Fin h) (x : GridOpening R c)
    (v : R) (zero : S.buying v = 0) :
    (S.nextOpening c oracle i x).value v = x.value v := by
  rw [← S.advance_response c oracle i x]
  exact S.advance_value_of_buying_eq_zero c i x _ v zero

theorem sweepPrefix_value_of_buying_eq_zero (x : GridOpening R c) (k : ℕ)
    (v : R) (zero : S.buying v = 0) :
    (S.sweepPrefix c oracle x k).value v = x.value v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < h
    · simp only [sweepPrefix, dite_eq_left hk]
      rw [S.nextOpening_value_of_buying_eq_zero c oracle _ _ v zero, ih]
    · simpa only [sweepPrefix, dite_eq_right hk] using ih

theorem start_value_of_buying_eq_zero (t : ℕ) (v : R) (zero : S.buying v = 0) :
    (S.start c oracle t).value v = spacing c.denominator := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change discount c.denominator c.eta
      ((S.sweepPrefix c oracle (S.start c oracle t) h).value v) = _
    rw [S.sweepPrefix_value_of_buying_eq_zero c oracle _ h v zero, ih]
    exact discount_spacing c

theorem openingAt_value_of_buying_eq_zero (t k : ℕ) (v : R)
    (zero : S.buying v = 0) :
    (S.openingAt c oracle t k).value v = spacing c.denominator := by
  rw [openingAt, S.sweepPrefix_value_of_buying_eq_zero c oracle _ k v zero]
  exact S.start_value_of_buying_eq_zero c oracle t v zero

theorem endOpening_value_of_buying_eq_zero (t : ℕ) (v : R)
    (zero : S.buying v = 0) :
    (S.endOpening c oracle t).value v = spacing c.denominator :=
  S.openingAt_value_of_buying_eq_zero c oracle t h v zero

theorem recordedPrefix_value_of_buying_eq_zero (t : ℕ)
    (initial : ∀ i, UnitFlow (P i)) (k : ℕ) (v : R) (zero : S.buying v = 0) :
    (S.recordedPrefix c oracle (S.start c oracle t) initial k).opening.value v =
      spacing c.denominator := by
  rw [recordedPrefix_opening]
  exact S.openingAt_value_of_buying_eq_zero c oracle t k v zero

/-- The final stored opening is the last sweep endpoint, without a final
discount. A zero-sweep execution returns its initial state. -/
theorem recordedSweeps_finalOpening (hh : 0 < h) (t : ℕ)
    (initial : ∀ i, UnitFlow (P i)) (T : ℕ) :
    (S.recordedSweeps c oracle hh (S.start c oracle t) initial T).finalOpening =
      if T = 0 then S.start c oracle t else S.endOpening c oracle (t + T - 1) := by
  induction T generalizing t initial with
  | zero => rfl
  | succ T ih =>
    by_cases zero : T = 0
    · subst T
      simp only [recordedSweeps, ite_true, Nat.succ_ne_zero, ite_false,
        Nat.add_sub_cancel, recordedPrefix_opening]
      rfl
    · simp only [recordedSweeps, ite_eq_right zero, Nat.succ_ne_zero, ite_false]
      have next :
          (S.recordedPrefix c oracle (S.start c oracle t) initial h).opening.discounted c =
            S.start c oracle (t + 1) := by
        rw [recordedPrefix_opening]
        rfl
      rw [next, ih, ite_eq_right zero]
      congr 1
      omega

theorem recordedSweeps_value_of_buying_eq_zero (hh : 0 < h) (t : ℕ)
    (initial : ∀ i, UnitFlow (P i)) (T : ℕ) (v : R) (zero : S.buying v = 0) :
    (S.recordedSweeps c oracle hh (S.start c oracle t) initial T).finalOpening.value v =
      spacing c.denominator := by
  rw [S.recordedSweeps_finalOpening c oracle hh t initial T]
  split_ifs
  · exact S.start_value_of_buying_eq_zero c oracle t v zero
  · exact S.endOpening_value_of_buying_eq_zero c oracle _ v zero

/-- Only strictly positive buying coefficients require stored opening entries. -/
abbrev PositiveResource := {v : R // 0 < S.buying v}

abbrev CompressedOpening := GridOpening S.PositiveResource c

def restrictOpening (x : GridOpening R c) : S.CompressedOpening c where
  value := fun v => x.value v.val
  grid := fun v => x.grid v.val
  lower := fun v => x.lower v.val
  upper := fun v => x.upper v.val

/-- Expansion is a view with the proved initial spacing outside the stored
positive-buying coordinates. -/
def expandOpening (x : S.CompressedOpening c) : GridOpening R c where
  value := fun v => if positive : 0 < S.buying v then x.value ⟨v, positive⟩
    else spacing c.denominator
  grid := fun v => by
    split_ifs
    · exact x.grid _
    · exact ⟨1, by simp [spacing]⟩
  lower := fun v => by
    split_ifs
    · exact x.lower _
    · rfl
  upper := fun v => by
    split_ifs
    · exact x.upper _
    · exact (GridOpening.initial c : GridOpening R c).upper v

omit [Fintype R] [DecidableEq R] [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] in
@[simp] theorem restrict_expandOpening (x : S.CompressedOpening c) :
    S.restrictOpening c (S.expandOpening c x) = x := by
  apply GridOpening.ext
  intro v
  simp [restrictOpening, expandOpening, v.property]

omit [Fintype R] [DecidableEq R] [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] in
theorem expandOpening_value_of_buying_eq_zero (x : S.CompressedOpening c)
    (v : R) (zero : S.buying v = 0) :
    (S.expandOpening c x).value v = spacing c.denominator := by
  simp [expandOpening, zero]

omit [Fintype R] [DecidableEq R] [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] in
theorem expand_restrictOpening (x : GridOpening R c)
    (inactive : ∀ v, S.buying v = 0 → x.value v = spacing c.denominator) :
    S.expandOpening c (S.restrictOpening c x) = x := by
  apply GridOpening.ext
  intro v
  by_cases positive : 0 < S.buying v
  · simp [expandOpening, restrictOpening, positive]
  · have zero : S.buying v = 0 :=
      le_antisymm (le_of_not_gt positive) (S.buying_nonneg v)
    simpa only [expandOpening, dite_eq_right positive] using (inactive v zero).symm

theorem start_reconstruct (t : ℕ) :
    S.expandOpening c (S.restrictOpening c (S.start c oracle t)) = S.start c oracle t :=
  S.expand_restrictOpening c _ (S.start_value_of_buying_eq_zero c oracle t)

theorem openingAt_reconstruct (t k : ℕ) :
    S.expandOpening c (S.restrictOpening c (S.openingAt c oracle t k)) =
      S.openingAt c oracle t k :=
  S.expand_restrictOpening c _ (S.openingAt_value_of_buying_eq_zero c oracle t k)

theorem endOpening_reconstruct (t : ℕ) :
    S.expandOpening c (S.restrictOpening c (S.endOpening c oracle t)) =
      S.endOpening c oracle t :=
  S.expand_restrictOpening c _ (S.endOpening_value_of_buying_eq_zero c oracle t)

theorem recordedPrefix_opening_reconstruct (t : ℕ)
    (initial : ∀ i, UnitFlow (P i)) (k : ℕ) :
    S.expandOpening c (S.restrictOpening c
      (S.recordedPrefix c oracle (S.start c oracle t) initial k).opening) =
      (S.recordedPrefix c oracle (S.start c oracle t) initial k).opening :=
  S.expand_restrictOpening c _
    (S.recordedPrefix_value_of_buying_eq_zero c oracle t initial k)

theorem recordedSweeps_opening_reconstruct (hh : 0 < h) (t : ℕ)
    (initial : ∀ i, UnitFlow (P i)) (T : ℕ) :
    S.expandOpening c (S.restrictOpening c
      (S.recordedSweeps c oracle hh (S.start c oracle t) initial T).finalOpening) =
      (S.recordedSweeps c oracle hh (S.start c oracle t) initial T).finalOpening :=
  S.expand_restrictOpening c _
    (S.recordedSweeps_value_of_buying_eq_zero c oracle hh t initial T)

/-- A compressed transition uses exactly the existing oracle response at the
expanded state and stores only the positive-buying entries of its update. -/
def compressedNextOpening (i : Fin h) (x : S.CompressedOpening c) :
    S.CompressedOpening c :=
  S.restrictOpening c (S.nextOpening c oracle i (S.expandOpening c x))

theorem expand_compressedNextOpening (i : Fin h) (x : S.CompressedOpening c) :
    S.expandOpening c (S.compressedNextOpening c oracle i x) =
      S.nextOpening c oracle i (S.expandOpening c x) := by
  apply S.expand_restrictOpening c
  intro v zero
  rw [S.nextOpening_value_of_buying_eq_zero c oracle _ _ v zero]
  exact S.expandOpening_value_of_buying_eq_zero c x v zero

omit [Fintype R] [DecidableEq R] [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] in
theorem expandOpening_initial :
    S.expandOpening c (GridOpening.initial c) = (GridOpening.initial c : GridOpening R c) := by
  apply GridOpening.ext
  intro v
  simp [expandOpening, GridOpening.initial]

omit [Fintype R] [DecidableEq R] [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] in
theorem expandOpening_discounted (x : S.CompressedOpening c) :
    S.expandOpening c (x.discounted c) = (S.expandOpening c x).discounted c := by
  apply GridOpening.ext
  intro v
  by_cases positive : 0 < S.buying v
  · simp [expandOpening, GridOpening.discounted, positive]
  · simp [expandOpening, GridOpening.discounted, positive, discount_spacing]

def compressedSweepPrefix (x : S.CompressedOpening c) : ℕ → S.CompressedOpening c
  | 0 => x
  | k + 1 => if hk : k < h then
      S.compressedNextOpening c oracle ⟨k, hk⟩ (compressedSweepPrefix x k)
    else compressedSweepPrefix x k

theorem expand_compressedSweepPrefix (x : S.CompressedOpening c) (k : ℕ) :
    S.expandOpening c (S.compressedSweepPrefix c oracle x k) =
      S.sweepPrefix c oracle (S.expandOpening c x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < h
    · simp only [compressedSweepPrefix, sweepPrefix, dite_eq_left hk]
      rw [expand_compressedNextOpening, ih]
    · simpa only [compressedSweepPrefix, sweepPrefix, dite_eq_right hk] using ih

/-- The same sweep and discount recurrence with opening entries indexed only
by positive-buying resources. -/
def compressedStart : ℕ → S.CompressedOpening c
  | 0 => GridOpening.initial c
  | t + 1 => (S.compressedSweepPrefix c oracle (compressedStart t) h).discounted c

theorem expand_compressedStart (t : ℕ) :
    S.expandOpening c (S.compressedStart c oracle t) = S.start c oracle t := by
  induction t with
  | zero => exact S.expandOpening_initial c
  | succ t ih =>
    change S.expandOpening c
      ((S.compressedSweepPrefix c oracle (S.compressedStart c oracle t) h).discounted c) = _
    rw [expandOpening_discounted, expand_compressedSweepPrefix, ih]
    rfl

def compressedOpeningAt (t k : ℕ) : S.CompressedOpening c :=
  S.compressedSweepPrefix c oracle (S.compressedStart c oracle t) k

theorem expand_compressedOpeningAt (t k : ℕ) :
    S.expandOpening c (S.compressedOpeningAt c oracle t k) = S.openingAt c oracle t k := by
  rw [compressedOpeningAt, expand_compressedSweepPrefix, expand_compressedStart]
  rfl

theorem compressedOpeningAt_response_flow (t : ℕ) (i : Fin h) :
    (S.openingResponse c oracle i
      (S.expandOpening c (S.compressedOpeningAt c oracle t i.val))).flow =
      (S.reply c oracle t i).flow := by
  rw [expand_compressedOpeningAt]
  rfl

theorem compressedOpeningAt_response_price (t : ℕ) (i : Fin h) :
    (S.openingResponse c oracle i
      (S.expandOpening c (S.compressedOpeningAt c oracle t i.val))).price =
      (S.reply c oracle t i).price := by
  rw [expand_compressedOpeningAt]
  rfl

theorem recordedPrefix_flow_eq_compressedResponse (t : ℕ)
    (initial : ∀ i, UnitFlow (P i)) (k : ℕ) (i : Fin h) (processed : i.val < k) :
    (S.recordedPrefix c oracle (S.start c oracle t) initial k).flows i =
      (S.openingResponse c oracle i
        (S.expandOpening c (S.compressedOpeningAt c oracle t i.val))).flow := by
  rw [recordedPrefix_flow _ _ _ _ _ _ _ processed]
  exact (S.compressedOpeningAt_response_flow c oracle t i).symm

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
