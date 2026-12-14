import BuyAtBulkTight.Flow.UndirectedModel

set_option autoImplicit false

/-!
An attained maximum rational unit-bounded flow. Skew-symmetric amounts
are encoded by x(u,v)=(f(u,v)+1)/2 in the unit cube. All balances and
antisymmetry equations are actual pairs of rational linear inequalities.
-/

noncomputable section
namespace BuyAtBulkTight.Flow
open BuyAtBulk
open scoped BigOperators

variable {V : Type} [Fintype V]
local instance flowMaxDecEq : DecidableEq V := Classical.decEq _

abbrev Variable (V : Type) := Unit ⊕ (V × V)
abbrev Row (V : Type) := (Bool × Variable V) ⊕ ((V × V) ⊕ ((Bool × (V × V)) ⊕ (Bool × V)))
abbrev Coordinate (V : Type) := Variable V → ℚ

def valueMap : Coordinate V →ₗ[ℚ] ℚ := LinearMap.proj (.inl ())
def arcMap (u v : V) : Coordinate V →ₗ[ℚ] ℚ := LinearMap.proj (.inr (u,v))
def skewMap (u v : V) : Coordinate V →ₗ[ℚ] ℚ := arcMap u v + arcMap v u
def balanceMap (source target v : V) : Coordinate V →ₗ[ℚ] ℚ :=
  (2:ℚ) • (∑ u, arcMap v u) - imbalance source target v • valueMap

def flowLP (capacity : V → V → ℚ) (source target : V) : RationalLP.Problem (Variable V) (Row V) where
  row
    | .inl (upper,j) => if upper then LinearMap.proj j else -LinearMap.proj j
    | .inr (.inl (u,v)) => (2:ℚ) • arcMap u v
    | .inr (.inr (.inl (positive,(u,v)))) =>
      (if positive then (1:ℚ) else -1) • skewMap u v
    | .inr (.inr (.inr (positive,v))) =>
      (if positive then (1:ℚ) else -1) • balanceMap source target v
  bound
    | .inl (upper,_) => if upper then 1 else 0
    | .inr (.inl (u,v)) => capacity u v + 1
    | .inr (.inr (.inl (positive,_))) => if positive then 1 else -1
    | .inr (.inr (.inr (positive,_))) =>
      (if positive then (1:ℚ) else -1) * Fintype.card V
  objective := -valueMap

theorem flowLP_cube (capacity : V → V → ℚ) (source target : V) :
    (flowLP capacity source target).InUnitCube := by
  intro x hx j
  have low := hx (.inl (false,j))
  have high := hx (.inl (true,j))
  simp only [flowLP,Bool.false_eq_true,LinearMap.neg_apply,LinearMap.proj_apply,ite_false,ite_true,neg_nonpos] at low high
  exact ⟨low,high⟩

namespace BoundedFlow
variable {capacity : V → V → ℚ} {source target : V}

def coordinates (f : BoundedFlow capacity source target) : Coordinate V
  | .inl _ => f.value
  | .inr (u,v) => (f.amount u v + 1)/2

theorem coordinate_bounds (f : BoundedFlow capacity source target)
    (upper : ∀ u v, capacity u v ≤ 1) (j : Variable V) :
    0 ≤ f.coordinates j ∧ f.coordinates j ≤ 1 := by
  cases j with
  | inl unit => exact ⟨f.value_nonnegative,f.value_le_one⟩
  | inr pair =>
    have low := f.amount_ge_neg_one upper pair.1 pair.2
    have high := f.amount_le_one upper pair.1 pair.2
    dsimp only [coordinates]
    constructor <;> linarith

theorem skew_coordinates (f : BoundedFlow capacity source target) (u v : V) :
    skewMap u v f.coordinates = 1 := by
  simp only [skewMap,arcMap,LinearMap.add_apply,LinearMap.proj_apply,coordinates]
  rw [f.antisymm u v]
  ring

theorem balance_coordinates (f : BoundedFlow capacity source target) (v : V) :
    balanceMap source target v f.coordinates = Fintype.card V := by
  simp only [balanceMap,arcMap,valueMap,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.proj_apply,coordinates,smul_eq_mul]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_add_distrib,f.balance]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  ring

theorem coordinates_feasible (f : BoundedFlow capacity source target)
    (upper : ∀ u v, capacity u v ≤ 1) :
    (flowLP capacity source target).Feasible f.coordinates := by
  intro row
  cases row with
  | inl pair =>
    rcases pair with ⟨isUpper,j⟩
    cases isUpper
    · simpa only [flowLP,Bool.false_eq_true,ite_false,LinearMap.neg_apply,LinearMap.proj_apply,neg_nonpos]
        using (f.coordinate_bounds upper j).1
    · simpa only [flowLP,ite_true,LinearMap.proj_apply] using (f.coordinate_bounds upper j).2
  | inr row => cases row with
    | inl pair =>
      have bound := f.capacity_bound pair.1 pair.2
      simp only [flowLP,arcMap,LinearMap.smul_apply,LinearMap.proj_apply,coordinates,smul_eq_mul]
      linarith
    | inr row => cases row with
      | inl data =>
        rcases data with ⟨positive,u,v⟩
        simp only [flowLP,LinearMap.smul_apply,smul_eq_mul,f.skew_coordinates]
        cases positive <;> norm_num
      | inr data =>
        rcases data with ⟨positive,v⟩
        simp only [flowLP,LinearMap.smul_apply,smul_eq_mul,f.balance_coordinates,le_refl]

end BoundedFlow

theorem feasible_skew (capacity : V → V → ℚ) (source target : V)
    (x : Coordinate V) (hx : (flowLP capacity source target).Feasible x) (u v : V) :
    skewMap u v x = 1 := by
  have high := hx (.inr (.inr (.inl (true,(u,v)))))
  have low := hx (.inr (.inr (.inl (false,(u,v)))))
  simp only [flowLP,Bool.false_eq_true,ite_true,ite_false,LinearMap.smul_apply,smul_eq_mul,one_mul,neg_one_mul] at high low
  linarith

theorem feasible_balance (capacity : V → V → ℚ) (source target : V)
    (x : Coordinate V) (hx : (flowLP capacity source target).Feasible x) (v : V) :
    balanceMap source target v x = Fintype.card V := by
  have high := hx (.inr (.inr (.inr (true,v))))
  have low := hx (.inr (.inr (.inr (false,v))))
  simp only [flowLP,Bool.false_eq_true,ite_true,ite_false,LinearMap.smul_apply,smul_eq_mul,one_mul,neg_one_mul] at high low
  linarith

def ofCoordinates (capacity : V → V → ℚ) (source target : V)
    (x : Coordinate V) (hx : (flowLP capacity source target).Feasible x) :
    BoundedFlow capacity source target where
  amount u v := 2*x (.inr (u,v))-1
  value := x (.inl ())
  antisymm u v := by
    have skew := feasible_skew capacity source target x hx u v
    simp only [skewMap,arcMap,LinearMap.add_apply,LinearMap.proj_apply] at skew
    linarith
  capacity_bound u v := by
    have bound := hx (.inr (.inl (u,v)))
    simp only [flowLP,arcMap,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul] at bound
    linarith
  balance v := by
    have balance := feasible_balance capacity source target x hx v
    simp only [balanceMap,arcMap,valueMap,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.sum_apply,LinearMap.proj_apply,smul_eq_mul] at balance
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    linarith
  value_nonnegative := (flowLP_cube capacity source target x hx (.inl ())).1
  value_le_one := (flowLP_cube capacity source target x hx (.inl ())).2

/-- An actual rational maximizer is obtained from a bounded finite LP. -/
theorem exists_maximal_flow (capacity : V → V → ℚ) (source target : V)
    (nonnegative : ∀ u v, 0 ≤ capacity u v) (upper : ∀ u v, capacity u v ≤ 1) :
    ∃ f : BoundedFlow capacity source target, ∀ g : BoundedFlow capacity source target,
      g.value ≤ f.value := by
  let zero : BoundedFlow capacity source target := BoundedFlow.zero nonnegative
  obtain ⟨x,hx,minimum⟩ := (flowLP capacity source target).minimum_attained
    (flowLP_cube capacity source target) ⟨zero.coordinates,zero.coordinates_feasible upper⟩
  refine ⟨ofCoordinates capacity source target x hx,?_⟩
  intro g
  have bound := minimum g.coordinates (g.coordinates_feasible upper)
  simp only [flowLP,LinearMap.neg_apply,valueMap,LinearMap.proj_apply,BoundedFlow.coordinates] at bound
  change g.value ≤ x (.inl ())
  linarith

#print axioms exists_maximal_flow

end BuyAtBulkTight.Flow
