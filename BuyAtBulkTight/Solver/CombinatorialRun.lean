import BuyAtBulkTight.Solver.PricedPaths
import BuyAtBulkTight.Solver.PriceWeights

set_option autoImplicit false

/-! Actual finite shortest-path choices driven by their own previous price updates. -/
noncomputable section
namespace BuyAtBulkTight.Solver.CombinatorialRun
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}
variable (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) (eta : ℝ)

def weightShares (w : Fin h → V → ℝ) (i : Fin h) (v : V) : ℝ :=
  lp.buying v * (w i v / ∑ j, w j v)

def chosen (w : Fin h → V → ℝ) (i : Fin h) : G.Path (lp.source i) (lp.target i) :=
  lp.path i (PricedPaths.chooseIndex lp (PricedPaths.charges lp demand (weightShares lp w)) i)

def state : ℕ → Fin h → V → ℝ
  | 0 => fun _ _ => 1
  | t+1 => fun i v => state t i v *
    (1 + eta * (if v ∈ (chosen lp demand (state t) i).val.support then 1 else 0))

def sample (t : ℕ) (i : Fin h) : G.Path (lp.source i) (lp.target i) :=
  chosen lp demand (state lp demand eta t) i

def used (v : V) (t : ℕ) (i : Fin h) : Bool :=
  decide (v ∈ (sample lp demand eta t i).val.support)

theorem state_eq_weight (t : ℕ) (i : Fin h) (v : V) :
    state lp demand eta t i v = PriceWeights.weight eta (used lp demand eta v) t i := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [state, PriceWeights.weight_succ]
    dsimp only
    rw [ih]
    by_cases hv : v ∈ (chosen lp demand (state lp demand eta t) i).val.support
    · simp [PriceWeights.indicator, used, sample, hv]
    · simp [PriceWeights.indicator, used, sample, hv]

theorem state_pos (heta : 0 ≤ eta) (t : ℕ) (i : Fin h) (v : V) :
    0 < state lp demand eta t i v := by
  rw [state_eq_weight]
  exact PriceWeights.weight_pos eta heta _ t i

def roundShares (t : ℕ) : Fin h → V → ℝ := weightShares lp (state lp demand eta t)

theorem roundShares_eq (t : ℕ) (i : Fin h) (v : V) :
    roundShares lp demand eta t i v =
      lp.buying v * PriceWeights.share eta (used lp demand eta v) t i := by
  unfold roundShares weightShares PriceWeights.share PriceWeights.mass
  simp_rw [state_eq_weight]

theorem roundShares_nonneg (hh : 0 < h) (heta : 0 ≤ eta) (t : ℕ) (i : Fin h) (v : V) :
    0 ≤ roundShares lp demand eta t i v := by
  rw [roundShares_eq]
  exact mul_nonneg (lp.buying_nonneg v) (PriceWeights.share_nonneg hh eta heta _ t i)

theorem roundShares_sum (hh : 0 < h) (heta : 0 ≤ eta) (t : ℕ) (v : V) :
    ∑ i, roundShares lp demand eta t i v = lp.buying v := by
  simp_rw [roundShares_eq]
  rw [← Finset.mul_sum, PriceWeights.sum_share_eq_one hh eta heta, mul_one]

def roundCost (t : ℕ) : ℝ :=
  PricedPaths.totalPrice lp demand (roundShares lp demand eta t)

theorem roundCost_le_objective (hh : 0 < h) (heta : 0 ≤ eta) (t : ℕ) :
    roundCost lp demand eta t ≤ Deletion.objective lp demand :=
  PricedPaths.totalPrice_le_objective lp demand _
    (roundShares_nonneg lp demand eta hh heta t) (roundShares_sum lp demand eta hh heta t)

theorem sample_available (t : ℕ) (i : Fin h) :
    ∃ p ∈ lp.paths i, sample lp demand eta t i = lp.path i p := by
  exact ⟨_, PricedPaths.choose_mem lp _ i, rfl⟩

def roundBuying (t : ℕ) : ℝ :=
  ∑ v, lp.buying v * PriceWeights.charge eta (used lp demand eta v) t

def roundRental (t : ℕ) : ℝ :=
  ∑ i, demand i * walkCost lp.length (sample lp demand eta t i).val

theorem path_cost_as_indicators (w : V → ℝ) {s t : V} (p : G.Path s t) :
    walkCost w p.val = ∑ v, w v * (if v ∈ p.val.support then 1 else 0) := by
  rw [pathCost_eq_sum]
  calc
    _ = ∑ v ∈ p.val.support.toFinset, w v * (if v ∈ p.val.support then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [List.mem_toFinset.mp hv]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [List.mem_toFinset] at hv
      simp [hv]

theorem roundCost_decomposition (t : ℕ) :
    roundCost lp demand eta t = roundBuying lp demand eta t + roundRental lp demand eta t := by
  have hp : ∀ i,
      PricedPaths.pathCost lp (PricedPaths.charges lp demand (roundShares lp demand eta t)) i
        (PricedPaths.chooseIndex lp (PricedPaths.charges lp demand (roundShares lp demand eta t)) i) =
      (∑ v, roundShares lp demand eta t i v * PriceWeights.indicator (used lp demand eta v) t i) +
        demand i * walkCost lp.length (sample lp demand eta t i).val := by
    intro i
    change walkCost (PricedPaths.charges lp demand (roundShares lp demand eta t) i)
      (sample lp demand eta t i).val = _
    rw [path_cost_as_indicators, path_cost_as_indicators]
    simp only [PricedPaths.charges, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      PriceWeights.indicator, used, decide_eq_true_eq, mul_assoc]
  unfold roundCost PricedPaths.totalPrice
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  unfold roundBuying PriceWeights.charge
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [roundShares_eq]
  ring

theorem roundRental_nonneg (hd : ∀ i, 0 ≤ demand i) (t : ℕ) :
    0 ≤ roundRental lp demand eta t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hd i)
    (walkCost_nonneg lp.length lp.length_nonneg _)

end BuyAtBulkTight.Solver.CombinatorialRun
