import BuyAtBulkTight.Solver.PricedPaths
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

/-! The uniform average of actual path choices is a feasible fractional LP.
Its opening is exactly the maximum commodity usage frequency, represented
by an integer count divided by the number of rounds. -/
noncomputable section
namespace BuyAtBulkTight.Solver.AveragePaths
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

variable (lp : FinitePathLP G (Fin h) P)

abbrev Samples := ℕ → ∀ i, G.Path (lp.source i) (lp.target i)

def count (sample : Samples lp) (T : ℕ) (i : Fin h) (v : V) : ℕ :=
  ∑ t ∈ Finset.range T,if v ∈ (sample t i).val.support then 1 else 0

def maxCount (sample : Samples lp) (T : ℕ) (v : V) : ℕ :=
  Finset.univ.sup (fun i => count lp sample T i v)

theorem count_le_rounds (sample : Samples lp) (T : ℕ) (i : Fin h) (v : V) :
    count lp sample T i v ≤ T := by
  calc
    _ ≤ ∑ _t ∈ Finset.range T,1 := Finset.sum_le_sum fun t _ => by split_ifs <;> omega
    _ = T := by simp

theorem count_le_max (sample : Samples lp) (T : ℕ) (i : Fin h) (v : V) :
    count lp sample T i v ≤ maxCount lp sample T v :=
  Finset.le_sup (f := fun j => count lp sample T j v) (Finset.mem_univ i)

theorem maxCount_le_rounds (sample : Samples lp) (T : ℕ) (v : V) :
    maxCount lp sample T v ≤ T := Finset.sup_le fun i _ => count_le_rounds lp sample T i v

theorem uniform_load (sample : Samples lp) (T : ℕ) (i : Fin h) (v : V) :
    resourceLoad (Finset.univ : Finset (Fin T)) (fun _ => (1:ℝ)/T)
      (fun t => (sample t i).val.support.toFinset) v = (count lp sample T i v : ℝ)/T := by
  unfold resourceLoad
  simp only [List.mem_toFinset]
  calc
    _ = (∑ t : Fin T,(if v ∈ (sample t i).val.support then (1:ℝ) else 0))/T := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> simp
    _ = _ := by
      congr 1
      calc
        _ = ∑ t ∈ Finset.range T,if v ∈ (sample t i).val.support then (1:ℝ) else 0 :=
          Fin.sum_univ_eq_sum_range
            (fun t : ℕ => if v ∈ (sample t i).val.support then (1:ℝ) else 0) T
        _ = _ := by simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

def averaged (sample : Samples lp) (T : ℕ) (hT : 0 < T) :
    FinitePathLP G (Fin h) (fun _ => Fin T) where
  source := lp.source
  target := lp.target
  paths := fun _ => Finset.univ
  path i t := sample t i
  flow := fun _ _ => (1:ℝ)/T
  buying := lp.buying
  length := lp.length
  opening := fun v => (maxCount lp sample T v : ℝ)/T
  buying_nonneg := lp.buying_nonneg
  length_nonneg := lp.length_nonneg
  opening_nonneg v := by positivity
  opening_le_one v := by
    apply (div_le_one (by exact_mod_cast hT : (0:ℝ)<T)).mpr
    exact_mod_cast maxCount_le_rounds lp sample T v
  flow_nonneg _ _ := by positivity
  unit _ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have htR : (0:ℝ)<T := by exact_mod_cast hT
    field_simp [htR.ne']
  capacity i v := by
    rw [uniform_load]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
    exact_mod_cast count_le_max lp sample T i v
  source_buying := lp.source_buying
  source_length := lp.source_length
  target_buying := lp.target_buying
  target_length := lp.target_length

theorem averaged_length (sample : Samples lp) (T : ℕ) (hT : 0 < T) (i : Fin h) :
    (averaged lp sample T hT).fractionalLength i =
      (∑ t ∈ Finset.range T,walkCost lp.length (sample t i).val)/T := by
  change (∑ t : Fin T,(1:ℝ)/T * walkCost lp.length (sample t i).val) = _
  calc
    _ = (∑ t : Fin T,walkCost lp.length (sample t i).val)/T := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun t : ℕ => walkCost lp.length (sample t i).val) T

theorem averaged_rental (sample : Samples lp) (T : ℕ) (hT : 0 < T) (demand : Fin h → ℝ) :
    fractionalRental (averaged lp sample T hT) demand =
      (∑ t ∈ Finset.range T,∑ i,demand i*walkCost lp.length (sample t i).val)/T := by
  unfold fractionalRental
  simp_rw [averaged_length,Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms averaged
#print axioms averaged_rental

end BuyAtBulkTight.Solver.AveragePaths
