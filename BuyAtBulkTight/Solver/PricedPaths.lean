import BuyAtBulkTight.Solver.ExpensiveResources
import BuyAtBulkTight.Spanner.CoverAssembly

set_option autoImplicit false

/-! Actual minimum-price path choices and the commodity-share lower bound.
The path inventory is explicit; each selected object is an actual graph path.
No assumed shortest-path oracle appears in these statements. -/
noncomputable section
namespace BuyAtBulkTight.Solver.PricedPaths
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

theorem paths_nonempty (lp : FinitePathLP G (Fin h) P) (i : Fin h) :
    (lp.paths i).Nonempty := by
  classical
  by_contra hn
  have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
  have unit := lp.unit i
  rw [hempty,Finset.sum_empty] at unit
  exact zero_ne_one unit

def pathCost (lp : FinitePathLP G (Fin h) P) (charges : Fin h → V → ℝ)
    (i : Fin h) (p : P i) : ℝ := walkCost (charges i) (lp.path i p).val

theorem exists_cheapest (lp : FinitePathLP G (Fin h) P) (charges : Fin h → V → ℝ)
    (i : Fin h) : ∃ p ∈ lp.paths i, ∀ q ∈ lp.paths i,
      pathCost lp charges i p ≤ pathCost lp charges i q := by
  classical
  exact Finset.exists_min_image (lp.paths i) (pathCost lp charges i) (paths_nonempty lp i)

def chooseIndex (lp : FinitePathLP G (Fin h) P) (charges : Fin h → V → ℝ) (i : Fin h) : P i :=
  Classical.choose (exists_cheapest lp charges i)

theorem choose_mem (lp : FinitePathLP G (Fin h) P) (charges : Fin h → V → ℝ) (i : Fin h) :
    chooseIndex lp charges i ∈ lp.paths i := (Classical.choose_spec (exists_cheapest lp charges i)).1

theorem choose_le (lp : FinitePathLP G (Fin h) P) (charges : Fin h → V → ℝ)
    (i : Fin h) (p : P i) (hp : p ∈ lp.paths i) :
    pathCost lp charges i (chooseIndex lp charges i) ≤ pathCost lp charges i p :=
  (Classical.choose_spec (exists_cheapest lp charges i)).2 p hp

theorem choose_le_mean (lp : FinitePathLP G (Fin h) P) (charges : Fin h → V → ℝ)
    (i : Fin h) : pathCost lp charges i (chooseIndex lp charges i) ≤
      ∑ p ∈ lp.paths i,lp.flow i p * pathCost lp charges i p := by
  calc
    _ = (∑ p ∈ lp.paths i,lp.flow i p) * pathCost lp charges i (chooseIndex lp charges i) := by
      rw [lp.unit i,one_mul]
    _ = ∑ p ∈ lp.paths i,lp.flow i p * pathCost lp charges i (chooseIndex lp charges i) :=
      Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (choose_le lp charges i p hp) (lp.flow_nonneg i p)

def output (lp : FinitePathLP G (Fin h) P) (charges : Fin h → V → ℝ) : IntegralOutput lp where
  bought := Finset.univ.biUnion (fun i => (lp.path i (chooseIndex lp charges i)).val.support.toFinset)
  path i := lp.path i (chooseIndex lp charges i)
  supported i v hv := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hv⟩

theorem output_buying_le_paths (lp : FinitePathLP G (Fin h) P) (charges : Fin h → V → ℝ) :
    (output lp charges).buying ≤ ∑ i,lp.pathBuying i (chooseIndex lp charges i) := by
  have hu := BuyAtBulkTight.Spanner.sum_biUnion_le Finset.univ
    (fun i => (lp.path i (chooseIndex lp charges i)).val.support.toFinset) lp.buying lp.buying_nonneg
  change (output lp charges).buying ≤ _ at hu
  apply hu.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  exact (pathCost_eq_sum lp.buying (lp.path i (chooseIndex lp charges i))).symm

def charges (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ)
    (shares : Fin h → V → ℝ) (i : Fin h) (v : V) : ℝ :=
  shares i v + demand i * lp.length v

def throughput (lp : FinitePathLP G (Fin h) P) (i : Fin h) (v : V) : ℝ :=
  resourceLoad (lp.paths i) (lp.flow i) (fun p => (lp.path i p).val.support.toFinset) v

theorem mean_charges (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ)
    (shares : Fin h → V → ℝ) (i : Fin h) :
    (∑ p ∈ lp.paths i,lp.flow i p * pathCost lp (charges lp demand shares) i p) =
      (∑ v,shares i v * throughput lp i v) + demand i * lp.fractionalLength i := by
  change (∑ p ∈ lp.paths i,lp.flow i p * walkCost (charges lp demand shares i) (lp.path i p).val) = _
  rw [lp.weighted_pathCost_eq_load]
  simp only [charges,add_mul,Finset.sum_add_distrib]
  congr 1
  have hl : lp.fractionalLength i = ∑ v,lp.length v * throughput lp i v :=
    lp.weighted_pathCost_eq_load lp.length i
  rw [hl,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [throughput,mul_assoc]

def totalPrice (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ)
    (shares : Fin h → V → ℝ) : ℝ :=
  ∑ i,pathCost lp (charges lp demand shares) i (chooseIndex lp (charges lp demand shares) i)

/-- Splitting each resource price among commodities gives a valid fractional
lower bound, using the actual cheapest path selected for every commodity. -/
theorem totalPrice_le_objective (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ)
    (shares : Fin h → V → ℝ) (hnon : ∀ i v,0 ≤ shares i v)
    (hsum : ∀ v,∑ i,shares i v = lp.buying v) :
    totalPrice lp demand shares ≤ Deletion.objective lp demand := by
  calc
    _ ≤ ∑ i,∑ p ∈ lp.paths i,lp.flow i p * pathCost lp (charges lp demand shares) i p :=
      Finset.sum_le_sum fun i _ => choose_le_mean lp _ i
    _ = (∑ v,∑ i,shares i v * throughput lp i v) + fractionalRental lp demand := by
      simp_rw [mean_charges,Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      rfl
    _ ≤ (∑ v,∑ i,shares i v * lp.opening v) + fractionalRental lp demand := by
      apply add_le_add _ (le_refl _)
      apply Finset.sum_le_sum
      intro v _
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lp.capacity i v) (hnon i v)
    _ = _ := by
      unfold Deletion.objective FinitePathLP.buyingBudget
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_mul,hsum v]

#print axioms totalPrice_le_objective

end BuyAtBulkTight.Solver.PricedPaths
