import BuyAtBulkTight.Solver.SequentialRun
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

/-! Feasible candidates and exact cancellation of the sequential grid errors. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

theorem sum_differences (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k+1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem sum_fin_differences (f : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, (f (i.val+1) - f i.val)) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1)-f k) n]
  exact sum_differences f n

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P) (c : Parameters) (oracle : S.ExcessOracle c.denominator)

def buyingMass : ℝ := ∑ v, S.buying v
def openingCost (x : R → ℝ) : ℝ := ∑ v, S.buying v * x v
def distanceSum (t : ℕ) : ℝ := ∑ i, S.distance i (S.reply c oracle t i).price
def priceWork (t : ℕ) : ℝ :=
  ∑ i, ∑ v, (S.reply c oracle t i).price v * (S.openingAt c oracle t i.val).value v
def sweepCostBound (t : ℕ) : ℝ := S.openingCost (S.endOpening c oracle t).value +
  ∑ i, S.excessCost i (S.openingAt c oracle t i.val).value (S.reply c oracle t i).flow

theorem buyingMass_nonneg : 0 ≤ S.buyingMass := Finset.sum_nonneg fun v _ => S.buying_nonneg v

theorem candidate_opening_bound (hh : 0 < h) (t : ℕ) (v : R) :
    (S.sweepCandidate c oracle hh t).opening v ≤ (S.endOpening c oracle t).value v +
      ∑ i, max (S.load i (S.reply c oracle t i).flow v - (S.openingAt c oracle t i.val).value v) 0 := by
  apply S.candidate_opening_le
  intro i
  have hex := le_max_left (S.load i (S.reply c oracle t i).flow v -
    (S.openingAt c oracle t i.val).value v) 0
  have hsum := Finset.single_le_sum
    (fun j (_ : j ∈ Finset.univ) => le_max_right
      (S.load j (S.reply c oracle t j).flow v - (S.openingAt c oracle t j.val).value v) 0)
    (Finset.mem_univ i)
  have hmono := S.openingAt_le_end c oracle t i v
  linarith

theorem candidate_cost_le (hh : 0 < h) (t : ℕ) :
    (S.sweepCandidate c oracle hh t).cost ≤ S.sweepCostBound c oracle t := by
  have hopen : (S.sweepCandidate c oracle hh t).buyingCost ≤
      ∑ v, S.buying v * ((S.endOpening c oracle t).value v +
        ∑ i, max (S.load i (S.reply c oracle t i).flow v -
          (S.openingAt c oracle t i.val).value v) 0) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (S.candidate_opening_bound c oracle hh t v) (S.buying_nonneg v)
  have heq : (∑ v, S.buying v * ((S.endOpening c oracle t).value v +
        ∑ i, max (S.load i (S.reply c oracle t i).flow v -
          (S.openingAt c oracle t i.val).value v) 0)) +
      (S.sweepCandidate c oracle hh t).rentalCost = S.sweepCostBound c oracle t := by
    simp only [sweepCostBound, openingCost, excessCost, FractionalRouting.rentalCost,
      sweepCandidate, candidate, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun v i => S.buying v *
      max (S.load i (S.reply c oracle t i).flow v - (S.openingAt c oracle t i.val).value v) 0)]
    ring
  exact (add_le_add hopen (le_refl _)).trans_eq heq

theorem sweepCostBound_identity (t : ℕ) :
    S.sweepCostBound c oracle t = S.distanceSum c oracle t +
      S.openingCost (S.endOpening c oracle t).value - S.priceWork c oracle t := by
  unfold sweepCostBound distanceSum priceWork
  simp_rw [(S.reply c oracle t _).primal_dual]
  rw [Finset.sum_sub_distrib]
  ring

theorem update_buying_bound (t : ℕ) (i : Fin h) (v : R) :
    S.buying v * ((S.openingAt c oracle t (i.val+1)).value v -
      (S.openingAt c oracle t i.val).value v) ≤
    c.eta * (S.reply c oracle t i).price v * (S.openingAt c oracle t i.val).value v +
      spacing c.denominator * S.buying v := by
  rw [S.openingAt_step c oracle t i v]
  have hu := update_le c.positive c.eta_pos.le ((S.openingAt c oracle t i.val).pos c v).le
    (normalize_nonneg (S.buying_nonneg v) ((S.reply c oracle t i).price_nonneg v))
  have hn := normalize_cancel (S.buying_nonneg v) ((S.reply c oracle t i).price_nonneg v)
    ((S.reply c oracle t i).price_le v)
  calc
    _ ≤ S.buying v * (c.eta * ((S.reply c oracle t i).price v / S.buying v) *
      (S.openingAt c oracle t i.val).value v + spacing c.denominator) :=
      mul_le_mul_of_nonneg_left hu (S.buying_nonneg v)
    _ = c.eta * (S.buying v * ((S.reply c oracle t i).price v / S.buying v)) *
      (S.openingAt c oracle t i.val).value v + spacing c.denominator * S.buying v := by ring
    _ = _ := by rw [hn]

theorem one_request_buying_bound (t : ℕ) (i : Fin h) :
    S.openingCost (S.openingAt c oracle t (i.val+1)).value -
      S.openingCost (S.openingAt c oracle t i.val).value ≤
    c.eta * (∑ v, (S.reply c oracle t i).price v * (S.openingAt c oracle t i.val).value v) +
      spacing c.denominator * S.buyingMass := by
  have hs := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => S.update_buying_bound c oracle t i v)
  simpa only [openingCost, buyingMass, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] using hs

theorem sweep_buying_bound (t : ℕ) :
    S.openingCost (S.endOpening c oracle t).value - S.openingCost (S.start c oracle t).value ≤
      c.eta * S.priceWork c oracle t + (h : ℝ) * spacing c.denominator * S.buyingMass := by
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => S.one_request_buying_bound c oracle t i)
  rw [sum_fin_differences (fun k => S.openingCost (S.openingAt c oracle t k).value) h] at hs
  simpa only [openingAt_zero, endOpening, priceWork, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc, mul_comm, mul_left_comm] using hs

theorem sweep_bound (t : ℕ) :
    c.eta * S.sweepCostBound c oracle t ≤ c.eta * S.distanceSum c oracle t -
      (1 - c.eta) * S.openingCost (S.endOpening c oracle t).value +
      S.openingCost (S.start c oracle t).value +
      (h : ℝ) * spacing c.denominator * S.buyingMass := by
  rw [S.sweepCostBound_identity c oracle t]
  have hs := S.sweep_buying_bound c oracle t
  nlinarith

theorem discounted_buying_bound (t : ℕ) :
    S.openingCost (S.start c oracle (t+1)).value ≤
      (1-c.eta) * S.openingCost (S.endOpening c oracle t).value +
        spacing c.denominator * S.buyingMass := by
  have hp : 0 ≤ 1-c.eta := by linarith [c.eta_lt_one]
  have hv : ∀ v, S.buying v * (S.start c oracle (t+1)).value v ≤
      S.buying v * ((1-c.eta)*(S.endOpening c oracle t).value v + spacing c.denominator) := by
    intro v
    rw [S.start_next c oracle t v]
    exact mul_le_mul_of_nonneg_left
      (gridRound_le_add c.positive (mul_nonneg hp ((S.endOpening c oracle t).pos c v).le))
      (S.buying_nonneg v)
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v
  calc
    _ ≤ ∑ v, S.buying v * ((1-c.eta)*(S.endOpening c oracle t).value v + spacing c.denominator) := hs
    _ = _ := by
      simp only [openingCost, buyingMass, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro v _ <;> ring

def gridError : ℝ := ((h : ℝ)+1) * spacing c.denominator * S.buyingMass

theorem sweep_amortized (t : ℕ) :
    c.eta * S.sweepCostBound c oracle t + S.openingCost (S.start c oracle (t+1)).value ≤
      c.eta * S.distanceSum c oracle t + S.openingCost (S.start c oracle t).value + S.gridError c := by
  have hs := S.sweep_bound c oracle t
  have hd := S.discounted_buying_bound c oracle t
  unfold gridError
  nlinarith

theorem cumulative_amortized (T : ℕ) :
    c.eta * (∑ t ∈ Finset.range T, S.sweepCostBound c oracle t) + S.openingCost (S.start c oracle T).value ≤
      c.eta * (∑ t ∈ Finset.range T, S.distanceSum c oracle t) +
        S.openingCost (S.start c oracle 0).value + (T : ℝ) * S.gridError c := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hs := S.sweep_amortized c oracle T
    simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

theorem initial_buying_le (T : ℕ) :
    S.openingCost (S.start c oracle 0).value ≤ S.openingCost (S.start c oracle T).value := by
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    ((S.start c oracle T).lower v) (S.buying_nonneg v)

/-- Exact grid-error cancellation, including the positive initial grid value. -/
theorem cumulative_cost_bound (T : ℕ) :
    c.eta * (∑ t ∈ Finset.range T, S.sweepCostBound c oracle t) ≤
      c.eta * (∑ t ∈ Finset.range T, S.distanceSum c oracle t) + (T : ℝ) * S.gridError c := by
  have ha := S.cumulative_amortized c oracle T
  have hi := S.initial_buying_le c oracle T
  linarith

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
