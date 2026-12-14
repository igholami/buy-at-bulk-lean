import BuyAtBulkTight.Solver.SequentialSelection

/-!
# A stored-response implementation of the sequential sweeps

The mathematical recurrence in `SequentialRun` describes each response by
re-evaluating its preceding prefix.  This file gives a recursive state
transition that stores each returned flow and calls the one-request interface
once per processed request.  It proves that the recorded responses and
candidates are the same as those in the analysis.

The counter below counts invocations of `ExcessOracle.solve`, not arithmetic
instructions and not an implementation of minimum-cost flow.  Real arithmetic
and the resource-indexed functions still need executable sparse refinements.
-/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

structure SweepRecord (R : Type) {h : ℕ} (P : Fin h → Type)
    [∀ i, Fintype (P i)] (c : Parameters) where
  opening : GridOpening R c
  flows : ∀ i, UnitFlow (P i)
  calls : ℕ

namespace ResourceSystem
variable (S : ResourceSystem R h P) (c : Parameters) (oracle : S.ExcessOracle c.denominator)

/-- Bundle the state-dependent premises with the state before taking a step. -/
def openingResponse (i : Fin h) (x : GridOpening R c) : S.ExcessResponse i x.value :=
  oracle.solve i x.value x.grid (x.bounded c)

/-- Update using the already obtained response. -/
def advance (i : Fin h) (x : GridOpening R c) (answer : S.ExcessResponse i x.value) :
    GridOpening R c := by
  let u := fun v => answer.price v / S.buying v
  have hu0 : ∀ v, 0 ≤ u v := fun v =>
    normalize_nonneg (S.buying_nonneg v) (answer.price_nonneg v)
  have hu1 : ∀ v, u v ≤ 1 := fun v =>
    normalize_le_one (S.buying_nonneg v) (answer.price_le v)
  have stop : ∀ v, 1 ≤ x.value v → u v = 0 := by
    intro v hv
    simp only [u, answer.saturated_zero v hv, zero_div]
  exact {
    value := fun v => update c.denominator c.eta (x.value v) (u v)
    grid := fun v => gridRound_onGrid _ _
    lower := fun v => (x.lower v).trans
      (update_ge c.positive c.eta_pos.le (x.pos c v).le (hu0 v))
    upper := fun v => update_cap c.positive c.eta_pos.le (x.pos c v).le (x.grid v)
      (x.upper v) (hu0 v) (hu1 v) (stop v) }

theorem advance_response (i : Fin h) (x : GridOpening R c) :
    S.advance c i x (S.openingResponse c oracle i x) =
      S.nextOpening c oracle i x := rfl

/-- Each recursive step shares its previous record and its single oracle response. -/
def recordedPrefix (start : GridOpening R c) (initial : ∀ i, UnitFlow (P i)) :
    ℕ → SweepRecord R P c
  | 0 => ⟨start, initial, 0⟩
  | k + 1 =>
    let previous := recordedPrefix start initial k
    if hk : k < h then
      let i : Fin h := ⟨k, hk⟩
      let answer := S.openingResponse c oracle i previous.opening
      ⟨S.advance c i previous.opening answer,
        Function.update previous.flows i answer.flow, previous.calls + 1⟩
    else previous

theorem recordedPrefix_opening (start : GridOpening R c) (initial : ∀ i, UnitFlow (P i))
    (k : ℕ) : (S.recordedPrefix c oracle start initial k).opening =
      S.sweepPrefix c oracle start k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < h
    · simp only [recordedPrefix, sweepPrefix, dite_eq_left hk]
      rw [ih]
      exact S.advance_response c oracle ⟨k,hk⟩ (S.sweepPrefix c oracle start k)
    · simpa only [recordedPrefix, sweepPrefix, dite_eq_right hk] using ih

theorem recordedPrefix_calls (start : GridOpening R c) (initial : ∀ i, UnitFlow (P i))
    (k : ℕ) : (S.recordedPrefix c oracle start initial k).calls = min k h := by
  induction k with
  | zero => simp only [recordedPrefix, Nat.zero_min]
  | succ k ih =>
    by_cases hk : k < h
    · simp only [recordedPrefix, dite_eq_left hk, ih]
      omega
    · simp only [recordedPrefix, dite_eq_right hk, ih]
      omega

theorem recordedPrefix_flow (start : GridOpening R c) (initial : ∀ i, UnitFlow (P i))
    (k : ℕ) (i : Fin h) (hi : i.val < k) :
    (S.recordedPrefix c oracle start initial k).flows i = (S.response c oracle start i).flow := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < h
    · simp only [recordedPrefix, dite_eq_left hk]
      by_cases equal : (⟨k,hk⟩ : Fin h) = i
      · subst i
        rw [Function.update_self]
        exact congrArg (fun x : GridOpening R c =>
          (S.openingResponse c oracle ⟨k,hk⟩ x).flow)
          (S.recordedPrefix_opening c oracle start initial k)
      · rw [Function.update_of_ne (Ne.symm equal)]
        apply ih
        have unequal : i.val ≠ k := by
          intro eq
          exact equal (Fin.ext eq.symm)
        omega
    · simp only [recordedPrefix, dite_eq_right hk]
      apply ih
      omega

def recordedCandidate (hh : 0 < h) (start : GridOpening R c)
    (initial : ∀ i, UnitFlow (P i)) : S.FractionalRouting :=
  S.candidate hh (S.recordedPrefix c oracle start initial h).flows

theorem recordedCandidate_eq (hh : 0 < h) (t : ℕ) (initial : ∀ i, UnitFlow (P i)) :
    S.recordedCandidate c oracle hh (S.start c oracle t) initial =
      S.sweepCandidate c oracle hh t := by
  have flows : (S.recordedPrefix c oracle (S.start c oracle t) initial h).flows =
      fun i => (S.reply c oracle t i).flow := by
    funext i
    exact S.recordedPrefix_flow c oracle _ initial h i i.isLt
  unfold recordedCandidate sweepCandidate
  rw [flows]

structure SweepSequence where
  candidates : List S.FractionalRouting
  finalOpening : GridOpening R c
  calls : ℕ

/-- A stored-response sequence. The last sweep is not discounted. -/
def recordedSweeps (hh : 0 < h) (start : GridOpening R c)
    (initial : ∀ i, UnitFlow (P i)) : ℕ → S.SweepSequence c
  | 0 => ⟨[], start, 0⟩
  | T + 1 =>
    let completed := S.recordedPrefix c oracle start initial h
    let candidate := S.candidate hh completed.flows
    if T = 0 then ⟨[candidate], completed.opening, completed.calls⟩
    else
      let remaining := recordedSweeps hh (completed.opening.discounted c) completed.flows T
      ⟨candidate :: remaining.candidates, remaining.finalOpening, completed.calls + remaining.calls⟩

theorem recordedSweeps_calls (hh : 0 < h) (start : GridOpening R c)
    (initial : ∀ i, UnitFlow (P i)) (T : ℕ) :
    (S.recordedSweeps c oracle hh start initial T).calls = h*T := by
  induction T generalizing start initial with
  | zero => simp only [recordedSweeps, Nat.mul_zero]
  | succ T ih =>
    by_cases zero : T = 0
    · subst T
      simp only [recordedSweeps, ite_true, recordedPrefix_calls, Nat.min_self, Nat.zero_add,
        Nat.mul_one]
    · simp only [recordedSweeps, ite_eq_right zero, recordedPrefix_calls, Nat.min_self, ih]
      rw [Nat.mul_succ]
      omega

theorem recordedSweeps_candidates (hh : 0 < h) (t : ℕ)
    (initial : ∀ i, UnitFlow (P i)) (T : ℕ) :
    (S.recordedSweeps c oracle hh (S.start c oracle t) initial T).candidates =
      (List.range T).map (fun j => S.sweepCandidate c oracle hh (t+j)) := by
  induction T generalizing t initial with
  | zero => rfl
  | succ T ih =>
    by_cases zero : T = 0
    · subst T
      simp only [recordedSweeps, ite_true]
      change [S.recordedCandidate c oracle hh (S.start c oracle t) initial] = _
      rw [recordedCandidate_eq]
      simp
    · simp only [recordedSweeps, ite_eq_right zero]
      have next : ((S.recordedPrefix c oracle (S.start c oracle t) initial h).opening).discounted c =
          S.start c oracle (t+1) := by
        rw [recordedPrefix_opening]
        rfl
      rw [next, ih]
      change S.recordedCandidate c oracle hh (S.start c oracle t) initial :: _ = _
      rw [recordedCandidate_eq, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      congr 1
      omega

theorem recordedSweeps_length (hh : 0 < h) (initial : ∀ i, UnitFlow (P i)) (T : ℕ) :
    (S.recordedSweeps c oracle hh (GridOpening.initial c) initial T).candidates.length = T := by
  change (S.recordedSweeps c oracle hh (S.start c oracle 0) initial T).candidates.length = T
  rw [recordedSweeps_candidates]
  simp

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
