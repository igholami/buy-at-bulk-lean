import BuyAtBulkTight.Solver.SequentialGrid
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

/-! Finite path flows and the exact one-request excess-flow interface.
The oracle assumption is confined to a primal--dual identity for a single
request. No sweep cost or approximation guarantee is part of this interface. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

structure ResourceSystem (R : Type) (h : ℕ) (P : Fin h → Type) where
  uses : ∀ i, P i → Finset R
  buying : R → ℝ
  rental : Fin h → R → ℝ
  buying_nonneg : ∀ v, 0 ≤ buying v
  rental_nonneg : ∀ i v, 0 ≤ rental i v

structure UnitFlow (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  unit : ∑ a, mass a = 1

namespace ResourceSystem
variable (S : ResourceSystem R h P)

def load (i : Fin h) (f : UnitFlow (P i)) (v : R) : ℝ :=
  ∑ p, if v ∈ S.uses i p then f.mass p else 0

theorem load_nonneg (i : Fin h) (f : UnitFlow (P i)) (v : R) : 0 ≤ S.load i f v := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact f.nonneg p
  · rfl

theorem load_le_one (i : Fin h) (f : UnitFlow (P i)) (v : R) : S.load i f v ≤ 1 := by
  rw [← f.unit]
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · rfl
  · exact f.nonneg p

def pathCost (i : Fin h) (price : R → ℝ) (p : P i) : ℝ :=
  ∑ v ∈ S.uses i p, (S.rental i v + price v)

def distance (i : Fin h) (price : R → ℝ) : ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty (S.pathCost i price)

theorem distance_le_path (i : Fin h) (price : R → ℝ) (p : P i) :
    S.distance i price ≤ S.pathCost i price p := by
  classical
  exact Finset.inf'_le _ (Finset.mem_univ p)

theorem mean_pathCost (i : Fin h) (price : R → ℝ) (f : UnitFlow (P i)) :
    (∑ p, f.mass p * S.pathCost i price p) =
      ∑ v, (S.rental i v + price v) * S.load i f v := by
  classical
  simp only [pathCost, load, Finset.mul_sum]
  calc
    _ = ∑ p, ∑ v, if v ∈ S.uses i p then f.mass p * (S.rental i v + price v) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp [mul_comm]

theorem distance_le_flow (i : Fin h) (price : R → ℝ) (f : UnitFlow (P i)) :
    S.distance i price ≤ ∑ v, (S.rental i v + price v) * S.load i f v := by
  rw [← S.mean_pathCost i price f]
  calc
    _ = ∑ p, f.mass p * S.distance i price := by rw [← Finset.sum_mul, f.unit, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (S.distance_le_path i price p) (f.nonneg p)

def excessCost (i : Fin h) (x : R → ℝ) (f : UnitFlow (P i)) : ℝ :=
  ∑ v, (S.rental i v * S.load i f v + S.buying v * max (S.load i f v - x v) 0)

structure ExcessResponse (i : Fin h) (x : R → ℝ) where
  flow : UnitFlow (P i)
  price : R → ℝ
  price_nonneg : ∀ v, 0 ≤ price v
  price_le : ∀ v, price v ≤ S.buying v
  saturated_zero : ∀ v, 1 ≤ x v → price v = 0
  primal_dual : S.excessCost i x flow = S.distance i price - ∑ v, price v * x v

/-- The precise conditional boundary for the faster solver. Calls require only
the grid and opening bounds that the algorithm itself maintains. -/
structure ExcessOracle (M : ℕ) where
  solve : ∀ i (x : R → ℝ), (∀ v, OnGrid M (x v)) →
    (∀ v, 0 ≤ x v ∧ x v ≤ 2) → S.ExcessResponse i x

structure FractionalRouting where
  flow : ∀ i, UnitFlow (P i)
  opening : R → ℝ
  opening_nonneg : ∀ v, 0 ≤ opening v
  opening_le_one : ∀ v, opening v ≤ 1
  capacity : ∀ i v, S.load i (flow i) v ≤ opening v

def FractionalRouting.buyingCost (f : S.FractionalRouting) : ℝ := ∑ v, S.buying v * f.opening v
def FractionalRouting.rentalCost (f : S.FractionalRouting) : ℝ :=
  ∑ i, ∑ v, S.rental i v * S.load i (f.flow i) v
def FractionalRouting.cost (f : S.FractionalRouting) : ℝ := f.buyingCost + f.rentalCost

theorem FractionalRouting.buying_nonneg (f : S.FractionalRouting) : 0 ≤ f.buyingCost :=
  Finset.sum_nonneg fun v _ => mul_nonneg (S.buying_nonneg v) (f.opening_nonneg v)

theorem FractionalRouting.rental_nonneg (f : S.FractionalRouting) : 0 ≤ f.rentalCost :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (S.rental_nonneg i v) (S.load_nonneg i (f.flow i) v)

def candidate (hh : 0 < h) (flow : ∀ i, UnitFlow (P i)) : S.FractionalRouting := by
  classical
  have hn : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  exact {
    flow := flow
    opening := fun v => Finset.univ.sup' hn (fun i => S.load i (flow i) v)
    opening_nonneg := fun v => (S.load_nonneg ⟨0, hh⟩ (flow ⟨0, hh⟩) v).trans
      (Finset.le_sup' (fun i => S.load i (flow i) v) (Finset.mem_univ ⟨0, hh⟩))
    opening_le_one := fun v => Finset.sup'_le hn _ (fun i _ => S.load_le_one i (flow i) v)
    capacity := fun i v => Finset.le_sup' (fun i => S.load i (flow i) v) (Finset.mem_univ i) }

theorem candidate_opening_le (hh : 0 < h) (flow : ∀ i, UnitFlow (P i)) (v : R) (b : ℝ)
    (hb : ∀ i, S.load i (flow i) v ≤ b) : (S.candidate hh flow).opening v ≤ b := by
  classical
  dsimp only [candidate]
  exact Finset.sup'_le _ _ (fun i _ => hb i)

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
