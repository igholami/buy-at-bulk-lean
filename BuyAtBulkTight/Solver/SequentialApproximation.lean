import BuyAtBulkTight.Solver.SequentialPrices
import BuyAtBulkTight.Solver.SequentialSelection

set_option autoImplicit false

/-! Comparator and best-candidate guarantees, derived from the actual execution. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P) (c : Parameters) (oracle : S.ExcessOracle c.denominator)

theorem distance_le_reference (f : S.FractionalRouting) (t : ℕ) (i : Fin h) :
    S.distance i (S.reply c oracle t i).price ≤
      (∑ v, S.rental i v * S.load i (f.flow i) v) +
        ∑ v, (S.reply c oracle t i).price v * f.opening v := by
  have hbase := S.distance_le_flow i (S.reply c oracle t i).price (f.flow i)
  simp only [add_mul, Finset.sum_add_distrib] at hbase
  apply hbase.trans
  apply add_le_add (le_refl _)
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (f.capacity i v) ((S.reply c oracle t i).price_nonneg v)

theorem distanceSum_le_reference (f : S.FractionalRouting) (t : ℕ) :
    S.distanceSum c oracle t ≤ f.rentalCost +
      ∑ v, (∑ i, (S.reply c oracle t i).price v) * f.opening v := by
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => S.distance_le_reference c oracle f t i
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i v => (S.reply c oracle t i).price v * f.opening v)] at hs
  simpa only [distanceSum, FractionalRouting.rentalCost, ← Finset.sum_mul] using hs

theorem cumulative_distance_le (f : S.FractionalRouting) (T : ℕ)
    (horizon : Real.log (2*(c.denominator : ℝ)) ≤ (T : ℝ)*c.eta^2) :
    (∑ t ∈ Finset.range T, S.distanceSum c oracle t) ≤ (T : ℝ)*(1+4*c.eta)*f.cost := by
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => S.distanceSum_le_reference c oracle f t
  have hpaid : (∑ t ∈ Finset.range T, ∑ v, (∑ i, (S.reply c oracle t i).price v)*f.opening v) ≤
      (T : ℝ)*(1+4*c.eta)*f.buyingCost := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    calc
      _ ≤ ∑ v, ((T : ℝ)*(1+4*c.eta)*S.buying v)*f.opening v :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
          (S.total_price_le c oracle T horizon v) (f.opening_nonneg v)
      _ = _ := by simp only [FractionalRouting.buyingCost, Finset.mul_sum, mul_assoc]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hnon : 0 ≤ (T : ℝ)*(4*c.eta)*f.rentalCost :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (by linarith [c.eta_pos])) (f.rental_nonneg S)
  unfold FractionalRouting.cost
  nlinarith

def bestIndex (hh : 0 < h) (T : ℕ) (_hT : 0 < T) : ℕ :=
  earliestMinimum (fun t => (S.sweepCandidate c oracle hh t).cost) T

theorem bestIndex_lt (hh : 0 < h) (T : ℕ) (hT : 0 < T) : S.bestIndex c oracle hh T hT < T :=
  earliestMinimum_lt _ T hT

theorem bestIndex_earliest (hh : 0 < h) (T : ℕ) (hT : 0 < T) (t : ℕ) (ht : t < T)
    (tie : (S.sweepCandidate c oracle hh t).cost ≤
      (S.sweepCandidate c oracle hh (S.bestIndex c oracle hh T hT)).cost) :
    S.bestIndex c oracle hh T hT ≤ t :=
  earliestMinimum_first _ T hT t ht tie

def bestCandidate (hh : 0 < h) (T : ℕ) (hT : 0 < T) : S.FractionalRouting :=
  S.sweepCandidate c oracle hh (S.bestIndex c oracle hh T hT)

theorem bestCandidate_le (hh : 0 < h) (T : ℕ) (hT : 0 < T) (t : ℕ) (ht : t < T) :
    (S.bestCandidate c oracle hh T hT).cost ≤ (S.sweepCandidate c oracle hh t).cost :=
  earliestMinimum_le_cost (fun j => (S.sweepCandidate c oracle hh j).cost) T hT t ht

theorem bestCandidate_le_total (hh : 0 < h) (T : ℕ) (hT : 0 < T) :
    (T : ℝ)*(S.bestCandidate c oracle hh T hT).cost ≤
      ∑ t ∈ Finset.range T, S.sweepCostBound c oracle t := by
  calc
    _ = ∑ _t ∈ Finset.range T, (S.bestCandidate c oracle hh T hT).cost := by simp
    _ ≤ _ := Finset.sum_le_sum fun t ht =>
      (S.bestCandidate_le c oracle hh T hT t (Finset.mem_range.mp ht)).trans (S.candidate_cost_le c oracle hh t)

/-- Conditional only on the explicit one-request excess-flow interface.
The returned candidate is feasible and compares with every supplied feasible
reference routing; no final objective bound is assumed by the oracle. -/
theorem bestCandidate_approximation (hh : 0 < h) (T : ℕ) (hT : 0 < T)
    (horizon : Real.log (2*(c.denominator : ℝ)) ≤ (T : ℝ)*c.eta^2)
    (f : S.FractionalRouting) (grid : S.gridError c ≤ 2*c.eta^2*f.cost) :
    (S.bestCandidate c oracle hh T hT).cost ≤ (1+6*c.eta)*f.cost := by
  have hbest := mul_le_mul_of_nonneg_left (S.bestCandidate_le_total c oracle hh T hT) c.eta_pos.le
  have hcan := S.cumulative_cost_bound c oracle T
  have hprice := mul_le_mul_of_nonneg_left (S.cumulative_distance_le c oracle f T horizon) c.eta_pos.le
  have herr := mul_le_mul_of_nonneg_left grid (Nat.cast_nonneg T)
  have hpos : 0 < c.eta*(T : ℝ) := mul_pos c.eta_pos (by exact_mod_cast hT)
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
