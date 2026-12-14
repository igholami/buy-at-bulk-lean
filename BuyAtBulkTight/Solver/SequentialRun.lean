import BuyAtBulkTight.Solver.SequentialModel

set_option autoImplicit false

/-! The sequential solver's actual feedback execution. Every oracle call is
made at its own preceding, proved bounded grid state. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential

structure Parameters where
  denominator : ℕ
  positive : 0 < denominator
  eta : ℝ
  eta_pos : 0 < eta
  eta_le : eta ≤ 1 / 4
  cap_le : 1 + eta + spacing denominator ≤ 2

theorem Parameters.eta_lt_one (c : Parameters) : c.eta < 1 := by linarith [c.eta_le]

structure GridOpening (R : Type) (c : Parameters) where
  value : R → ℝ
  grid : ∀ v, OnGrid c.denominator (value v)
  lower : ∀ v, spacing c.denominator ≤ value v
  upper : ∀ v, value v ≤ 1 + c.eta + spacing c.denominator

namespace GridOpening
variable {R : Type} (c : Parameters)

theorem pos (x : GridOpening R c) (v : R) : 0 < x.value v :=
  (spacing_pos c.positive).trans_le (x.lower v)

theorem bounded (x : GridOpening R c) (v : R) : 0 ≤ x.value v ∧ x.value v ≤ 2 :=
  ⟨(x.pos c v).le, (x.upper v).trans c.cap_le⟩

def initial : GridOpening R c where
  value := fun _ => spacing c.denominator
  grid := fun _ => ⟨1, by simp [spacing]⟩
  lower := fun _ => le_rfl
  upper := fun _ => by linarith [c.eta_pos]

def discounted (x : GridOpening R c) : GridOpening R c where
  value := fun v => discount c.denominator c.eta (x.value v)
  grid := fun v => gridRound_onGrid _ _
  lower := fun v => discount_lower c.positive c.eta_lt_one (x.pos c v)
  upper := fun v => (discount_le c.positive c.eta_pos.le (x.pos c v).le (x.grid v)).trans (x.upper v)

end GridOpening

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

namespace ResourceSystem
variable (S : ResourceSystem R h P) (c : Parameters) (oracle : S.ExcessOracle c.denominator)

def nextOpening (i : Fin h) (x : GridOpening R c) : GridOpening R c := by
  let answer := oracle.solve i x.value x.grid (x.bounded c)
  let u := fun v => answer.price v / S.buying v
  have hu0 : ∀ v, 0 ≤ u v := fun v => normalize_nonneg (S.buying_nonneg v) (answer.price_nonneg v)
  have hu1 : ∀ v, u v ≤ 1 := fun v => normalize_le_one (S.buying_nonneg v) (answer.price_le v)
  have stop : ∀ v, 1 ≤ x.value v → u v = 0 := by
    intro v hv
    simp only [u, answer.saturated_zero v hv, zero_div]
  exact {
    value := fun v => update c.denominator c.eta (x.value v) (u v)
    grid := fun v => gridRound_onGrid _ _
    lower := fun v => (x.lower v).trans (update_ge c.positive c.eta_pos.le (x.pos c v).le (hu0 v))
    upper := fun v => update_cap c.positive c.eta_pos.le (x.pos c v).le (x.grid v)
      (x.upper v) (hu0 v) (hu1 v) (stop v) }

def sweepPrefix (start : GridOpening R c) : ℕ → GridOpening R c
  | 0 => start
  | k + 1 => if hk : k < h then S.nextOpening c oracle ⟨k, hk⟩ (sweepPrefix start k) else sweepPrefix start k

def response (start : GridOpening R c) (i : Fin h) : S.ExcessResponse i (S.sweepPrefix c oracle start i.val).value :=
  oracle.solve i (S.sweepPrefix c oracle start i.val).value (S.sweepPrefix c oracle start i.val).grid
    ((S.sweepPrefix c oracle start i.val).bounded c)

theorem sweepPrefix_step (start : GridOpening R c) (i : Fin h) (v : R) :
    (S.sweepPrefix c oracle start (i.val + 1)).value v =
      update c.denominator c.eta ((S.sweepPrefix c oracle start i.val).value v)
        ((S.response c oracle start i).price v / S.buying v) := by
  simp only [sweepPrefix, dif_pos i.isLt]
  rfl

theorem sweepPrefix_monotone (start : GridOpening R c) (v : R) :
    Monotone (fun k => (S.sweepPrefix c oracle start k).value v) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k < h
  · rw [S.sweepPrefix_step c oracle start ⟨k, hk⟩ v]
    exact update_ge c.positive c.eta_pos.le ((S.sweepPrefix c oracle start k).pos c v).le
      (normalize_nonneg (S.buying_nonneg v) ((S.response c oracle start ⟨k, hk⟩).price_nonneg v))
  · simp only [sweepPrefix, dif_neg hk, le_refl]

def finish (start : GridOpening R c) : GridOpening R c := S.sweepPrefix c oracle start h

def start : ℕ → GridOpening R c
  | 0 => GridOpening.initial c
  | t + 1 => (S.finish c oracle (start t)).discounted c

def openingAt (t k : ℕ) : GridOpening R c := S.sweepPrefix c oracle (S.start c oracle t) k
def reply (t : ℕ) (i : Fin h) : S.ExcessResponse i (S.openingAt c oracle t i.val).value :=
  S.response c oracle (S.start c oracle t) i
def endOpening (t : ℕ) : GridOpening R c := S.openingAt c oracle t h

def sweepCandidate (hh : 0 < h) (t : ℕ) : S.FractionalRouting :=
  S.candidate hh (fun i => (S.reply c oracle t i).flow)

@[simp] theorem openingAt_zero (t : ℕ) : S.openingAt c oracle t 0 = S.start c oracle t := rfl
@[simp] theorem start_initial (v : R) : (S.start c oracle 0).value v = spacing c.denominator := rfl

theorem start_next (t : ℕ) (v : R) :
    (S.start c oracle (t+1)).value v = discount c.denominator c.eta ((S.endOpening c oracle t).value v) := rfl

theorem openingAt_step (t : ℕ) (i : Fin h) (v : R) :
    (S.openingAt c oracle t (i.val+1)).value v = update c.denominator c.eta ((S.openingAt c oracle t i.val).value v)
      ((S.reply c oracle t i).price v / S.buying v) := S.sweepPrefix_step c oracle _ i v

theorem openingAt_le_end (t : ℕ) (i : Fin h) (v : R) :
    (S.openingAt c oracle t i.val).value v ≤ (S.endOpening c oracle t).value v :=
  S.sweepPrefix_monotone c oracle _ v i.isLt.le

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
