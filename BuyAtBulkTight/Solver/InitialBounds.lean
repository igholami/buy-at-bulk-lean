import BuyAtBulkTight.Solver.PricedPaths

set_option autoImplicit false

/-! The actual uniform-price paths give the initial scale L, the hL upper
bound, and an exact solution when L=0. -/
noncomputable section
namespace BuyAtBulkTight.Solver.PricedPaths
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

def uniformShares (lp : FinitePathLP G (Fin h) P) (_i : Fin h) (v : V) : ℝ :=
  lp.buying v / h

theorem uniformShares_nonneg (lp : FinitePathLP G (Fin h) P) (i : Fin h) (v : V) :
    0 ≤ uniformShares lp i v := div_nonneg (lp.buying_nonneg v) (Nat.cast_nonneg _)

theorem uniformShares_sum (lp : FinitePathLP G (Fin h) P) (hh : 0 < h) (v : V) :
    (∑ i,uniformShares lp i v) = lp.buying v := by
  have hpos : (0:ℝ)<h := by exact_mod_cast hh
  simp only [uniformShares,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hpos.ne']

def lowerBound (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) : ℝ :=
  totalPrice lp demand (uniformShares lp)

def initialOutput (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) : IntegralOutput lp :=
  output lp (charges lp demand (uniformShares lp))

theorem lowerBound_le_objective (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hh : 0 < h) : lowerBound lp demand ≤ Deletion.objective lp demand :=
  totalPrice_le_objective lp demand (uniformShares lp)
    (uniformShares_nonneg lp) (uniformShares_sum lp hh)

theorem uniform_path_identity (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hh : 0 < h) (i : Fin h) (p : P i) :
    (h:ℝ) * pathCost lp (charges lp demand (uniformShares lp)) i p =
      lp.pathBuying i p + (h:ℝ) * demand i * lp.pathLength i p := by
  have hpos : (0:ℝ)<h := by exact_mod_cast hh
  change (h:ℝ) * walkCost (fun v => lp.buying v / h + demand i * lp.length v)
    (lp.path i p).val = walkCost lp.buying (lp.path i p).val +
      (h:ℝ) * demand i * walkCost lp.length (lp.path i p).val
  simp only [pathCost_eq_sum,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  field_simp [hpos.ne']
  <;> ring

theorem uniform_total_identity (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hh : 0 < h) :
    (h:ℝ) * lowerBound lp demand =
      (∑ i,lp.pathBuying i (chooseIndex lp (charges lp demand (uniformShares lp)) i)) +
        (h:ℝ) * (initialOutput lp demand).rental demand := by
  unfold lowerBound totalPrice
  rw [Finset.mul_sum]
  simp_rw [uniform_path_identity lp demand hh]
  rw [Finset.sum_add_distrib]
  congr 1
  unfold IntegralOutput.rental
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (h:ℝ)*demand i*lp.pathLength i _ = (h:ℝ)*(demand i*lp.pathLength i _)
  ring

theorem initial_rental_nonneg (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) :
    0 ≤ (initialOutput lp demand).rental demand :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hd i)
    (walkCost_nonneg lp.length lp.length_nonneg _)

theorem initialOutput_cost_le (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) (hh : 0 < h) :
    (initialOutput lp demand).objective demand ≤ (h:ℝ)*lowerBound lp demand := by
  have hh1 : (1:ℝ)≤h := by exact_mod_cast (show 1≤h from hh)
  have hr := initial_rental_nonneg lp demand hd
  have hb := output_buying_le_paths lp (charges lp demand (uniformShares lp))
  rw [uniform_total_identity lp demand hh]
  change (initialOutput lp demand).buying + (initialOutput lp demand).rental demand ≤ _
  apply add_le_add hb
  nlinarith

theorem initialOutput_cost_zero (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i,0 ≤ demand i) (hh : 0 < h)
    (hzero : lowerBound lp demand = 0) : (initialOutput lp demand).objective demand = 0 := by
  have upper := initialOutput_cost_le lp demand hd hh
  rw [hzero,mul_zero] at upper
  apply le_antisymm upper
  exact add_nonneg (Finset.sum_nonneg fun v _ => lp.buying_nonneg v)
    (initial_rental_nonneg lp demand hd)

#print axioms initialOutput_cost_le
#print axioms initialOutput_cost_zero

end BuyAtBulkTight.Solver.PricedPaths
