import BuyAtBulk.Model.NaturalLP
import BuyAtBulk.Model.RationalLP.Vertices
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false

/-!
# The global rational path LP for finite affine menus

The variables are actual path flows, option openings, and per-commodity
option usages. The finite rational linear program below encodes these
constraints and attains an exact minimum. This is mathematical minimum
attainment, separate from an executable polynomial-time LP solver.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff
open BuyAtBulk
open scoped BigOperators

structure GlobalMenuSolution (I : Instance) (A : Fin I.resourceCount → Type)
    [∀ v, Fintype (A v)] where
  flow : Fin I.requestCount → Fin I.pathCount → ℚ
  opening : (v : Fin I.resourceCount) → A v → ℚ
  usage : Fin I.requestCount → (v : Fin I.resourceCount) → A v → ℚ
  flow_nonneg : ∀ i p, 0 ≤ flow i p
  flow_unit : ∀ i, ∑ p, flow i p = 1
  flow_forbidden : ∀ i p, I.allowed i p = false → flow i p = 0
  opening_nonneg : ∀ v a, 0 ≤ opening v a
  usage_nonneg : ∀ i v a, 0 ≤ usage i v a
  capacity : ∀ i v a, usage i v a ≤ opening v a
  throughput : ∀ i v, (∑ a, usage i v a) =
    ∑ p, if v ∈ I.uses p then flow i p else 0
  opening_total : ∀ v, ∑ a, opening v a ≤ 1

namespace GlobalMenuSolution
variable {I : Instance} {A : Fin I.resourceCount → Type} [∀ v, Fintype (A v)]
    (S : GlobalMenuSolution I A)

def cost (buying rental : (v : Fin I.resourceCount) → A v → ℚ) : ℚ :=
  ∑ v, ∑ a, (buying v a * S.opening v a +
    rental v a * (∑ i, I.demand i * S.usage i v a))

theorem flow_le_one (i : Fin I.requestCount) (p : Fin I.pathCount) : S.flow i p ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := S.flow i)
    (fun q _ => S.flow_nonneg i q) (Finset.mem_univ p)
  rwa [S.flow_unit i] at h

theorem opening_le_one (v : Fin I.resourceCount) (a : A v) : S.opening v a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => S.opening_nonneg v b) (Finset.mem_univ a)).trans
    (S.opening_total v)

theorem usage_le_one (i : Fin I.requestCount) (v : Fin I.resourceCount) (a : A v) :
    S.usage i v a ≤ 1 := (S.capacity i v a).trans (S.opening_le_one v a)

def toFractional : I.FractionalSolution where
  opening v := ∑ a, S.opening v a
  flow := S.flow

theorem toFractional_feasible : I.Feasible S.toFractional := by
  refine ⟨?_, S.flow_nonneg, S.flow_forbidden, S.flow_unit, ?_⟩
  · intro v
    exact ⟨Finset.sum_nonneg (fun a _ => S.opening_nonneg v a), S.opening_total v⟩
  · intro i v
    change (∑ p, if v ∈ I.uses p then S.flow i p else 0) ≤ ∑ a, S.opening v a
    rw [← S.throughput i v]
    exact Finset.sum_le_sum (fun a _ => S.capacity i v a)

@[simp] theorem toFractional_flow (i : Fin I.requestCount) (p : Fin I.pathCount) :
    S.toFractional.flow i p = S.flow i p := rfl

@[simp] theorem toFractional_opening (v : Fin I.resourceCount) :
    S.toFractional.opening v = ∑ a, S.opening v a := rfl

theorem toFractional_throughput (i : Fin I.requestCount) (v : Fin I.resourceCount) :
    I.resourceFlow S.toFractional i v = ∑ a, S.usage i v a := (S.throughput i v).symm

variable (I A)

/-- A feasible natural-LP solution gives a feasible menu solution by
assigning each resource's opening and usage to one fixed option. -/
def ofFractional (f : I.FractionalSolution) (hf : I.Feasible f) (pick : ∀ v, A v) :
    GlobalMenuSolution I A := by
  classical
  refine {
    flow := f.flow
    opening := fun v a => if a = pick v then f.opening v else 0
    usage := fun i v a => if a = pick v then I.resourceFlow f i v else 0
    flow_nonneg := hf.2.1
    flow_unit := hf.2.2.2.1
    flow_forbidden := hf.2.2.1
    opening_nonneg := ?_
    usage_nonneg := ?_
    capacity := ?_
    throughput := ?_
    opening_total := ?_ }
  · intro v a
    split_ifs
    · exact (hf.1 v).1
    · exact le_rfl
  · intro i v a
    split_ifs
    · apply Finset.sum_nonneg
      intro p _
      split_ifs
      · exact hf.2.1 i p
      · exact le_rfl
    · exact le_rfl
  · intro i v a
    split_ifs
    · exact hf.2.2.2.2 i v
    · exact le_rfl
  · intro i v
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
    rfl
  · intro v
    simpa using (hf.1 v).2

end GlobalMenuSolution

namespace GlobalMenuLP
variable (I : Instance) (A : Fin I.resourceCount → Type) [∀ v, Fintype (A v)]

abbrev OptionIndex := (v : Fin I.resourceCount) × A v

/-- The variables consist of path flows, option openings, and option usages. -/
abbrev VariableIndex := (Fin I.requestCount × Fin I.pathCount) ⊕
  (OptionIndex I A ⊕ (Fin I.requestCount × OptionIndex I A))

abbrev Coordinate := VariableIndex I A → ℚ

/-- Box rows, unit-flow equations, forbidden-path rows, throughput equations,
option capacities, and total-opening constraints. -/
abbrev ConstraintIndex := (Bool × VariableIndex I A) ⊕
  ((Bool × Fin I.requestCount) ⊕
  ((Fin I.requestCount × Fin I.pathCount) ⊕
  ((Bool × Fin I.requestCount × Fin I.resourceCount) ⊕
  ((Fin I.requestCount × OptionIndex I A) ⊕ Fin I.resourceCount))))

def flowMap (i : Fin I.requestCount) (p : Fin I.pathCount) : Coordinate I A →ₗ[ℚ] ℚ :=
  LinearMap.proj (.inl (i, p))

def openingMap (v : Fin I.resourceCount) (a : A v) : Coordinate I A →ₗ[ℚ] ℚ :=
  LinearMap.proj (.inr (.inl ⟨v, a⟩))

def usageMap (i : Fin I.requestCount) (v : Fin I.resourceCount) (a : A v) :
    Coordinate I A →ₗ[ℚ] ℚ := LinearMap.proj (.inr (.inr (i, ⟨v, a⟩)))

def unitMap (i : Fin I.requestCount) : Coordinate I A →ₗ[ℚ] ℚ :=
  ∑ p, flowMap I A i p

def throughputMap (i : Fin I.requestCount) (v : Fin I.resourceCount) :
    Coordinate I A →ₗ[ℚ] ℚ :=
  (∑ a, usageMap I A i v a) -
    ∑ p, if v ∈ I.uses p then flowMap I A i p else 0

def linearProblem (buying rental : (v : Fin I.resourceCount) → A v → ℚ) :
    RationalLP.Problem (VariableIndex I A) (ConstraintIndex I A) where
  row
    | .inl (upper, c) => if upper then LinearMap.proj c else -LinearMap.proj c
    | .inr (.inl (positive, i)) =>
      (if positive then (1 : ℚ) else -1) • unitMap I A i
    | .inr (.inr (.inl (i, p))) => if I.allowed i p then 0 else flowMap I A i p
    | .inr (.inr (.inr (.inl (positive, i, v)))) =>
      (if positive then (1 : ℚ) else -1) • throughputMap I A i v
    | .inr (.inr (.inr (.inr (.inl (i, ⟨v, a⟩))))) =>
      usageMap I A i v a - openingMap I A v a
    | .inr (.inr (.inr (.inr (.inr v)))) => ∑ a, openingMap I A v a
  bound
    | .inl (upper, _) => if upper then 1 else 0
    | .inr (.inl (positive, _)) => if positive then 1 else -1
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr (.inl _)))) => 0
    | .inr (.inr (.inr (.inr (.inr _)))) => 1
  objective := ∑ v, ∑ a, (buying v a • openingMap I A v a +
    rental v a • (∑ i, I.demand i • usageMap I A i v a))

theorem linearProblem_in_cube (buying rental : (v : Fin I.resourceCount) → A v → ℚ) :
    (linearProblem I A buying rental).InUnitCube := by
  intro x hx c
  have hlo := hx (.inl (false, c))
  have hhi := hx (.inl (true, c))
  simp only [linearProblem, Bool.false_eq_true, ↓reduceIte, LinearMap.neg_apply,
    LinearMap.proj_apply, neg_nonpos] at hlo
  simp only [linearProblem, ↓reduceIte, LinearMap.proj_apply] at hhi
  exact ⟨hlo, hhi⟩

end GlobalMenuLP

namespace GlobalMenuSolution
variable {I : Instance} {A : Fin I.resourceCount → Type} [∀ v, Fintype (A v)]
    (S : GlobalMenuSolution I A)
open GlobalMenuLP

def coordinates : Coordinate I A
  | .inl (i, p) => S.flow i p
  | .inr (.inl ⟨v, a⟩) => S.opening v a
  | .inr (.inr (i, ⟨v, a⟩)) => S.usage i v a

theorem coordinate_bounds (c : VariableIndex I A) :
    0 ≤ S.coordinates c ∧ S.coordinates c ≤ 1 := by
  cases c with
  | inl ip => exact ⟨S.flow_nonneg ip.1 ip.2, S.flow_le_one ip.1 ip.2⟩
  | inr c => cases c with
    | inl va => exact ⟨S.opening_nonneg va.1 va.2, S.opening_le_one va.1 va.2⟩
    | inr iva => exact ⟨S.usage_nonneg iva.1 iva.2.1 iva.2.2,
        S.usage_le_one iva.1 iva.2.1 iva.2.2⟩

theorem unitMap_coordinates (i : Fin I.requestCount) :
    unitMap I A i S.coordinates = 1 := by
  simpa [unitMap, flowMap, coordinates, LinearMap.sum_apply] using S.flow_unit i

theorem throughputMap_coordinates (i : Fin I.requestCount) (v : Fin I.resourceCount) :
    throughputMap I A i v S.coordinates = 0 := by
  simp only [throughputMap, LinearMap.sub_apply, LinearMap.sum_apply]
  apply sub_eq_zero.mpr
  calc
    (∑ a, usageMap I A i v a S.coordinates) = ∑ a, S.usage i v a := by rfl
    _ = ∑ p, if v ∈ I.uses p then S.flow i p else 0 := S.throughput i v
    _ = ∑ p, (if v ∈ I.uses p then flowMap I A i p else 0) S.coordinates := by
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> rfl

theorem coordinates_feasible (buying rental : (v : Fin I.resourceCount) → A v → ℚ) :
    (linearProblem I A buying rental).Feasible S.coordinates := by
  intro c
  cases c with
  | inl uc =>
    rcases uc with ⟨upper, c⟩
    cases upper
    · simpa [linearProblem] using (S.coordinate_bounds c).1
    · simpa [linearProblem] using (S.coordinate_bounds c).2
  | inr c => cases c with
    | inl bi =>
      rcases bi with ⟨positive, i⟩
      simp only [linearProblem, LinearMap.smul_apply, smul_eq_mul,
        S.unitMap_coordinates, mul_one, le_refl]
    | inr c => cases c with
      | inl ip =>
        rcases ip with ⟨i, p⟩
        cases hp : I.allowed i p
        · simp [linearProblem, hp, flowMap, coordinates, S.flow_forbidden i p hp]
        · simp [linearProblem, hp]
      | inr c => cases c with
        | inl biv =>
          rcases biv with ⟨positive, i, v⟩
          simp only [linearProblem, LinearMap.smul_apply, smul_eq_mul,
            S.throughputMap_coordinates, mul_zero, le_refl]
        | inr c => cases c with
          | inl iva =>
            rcases iva with ⟨i, v, a⟩
            simpa [linearProblem, usageMap, openingMap, coordinates] using S.capacity i v a
          | inr v =>
            simpa [linearProblem, openingMap, coordinates, LinearMap.sum_apply]
              using S.opening_total v

theorem objective_coordinates (buying rental : (v : Fin I.resourceCount) → A v → ℚ) :
    (linearProblem I A buying rental).objective S.coordinates = S.cost buying rental := by
  simp only [linearProblem, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, openingMap, usageMap, LinearMap.proj_apply,
    coordinates, cost]

end GlobalMenuSolution

namespace GlobalMenuLP
variable (I : Instance) (A : Fin I.resourceCount → Type) [∀ v, Fintype (A v)]
variable (buying rental : (v : Fin I.resourceCount) → A v → ℚ)

/-- Decoding preserves every semantic feasibility condition. -/
def ofCoordinates (x : Coordinate I A) (hx : (linearProblem I A buying rental).Feasible x) :
    GlobalMenuSolution I A := by
  have hbox := linearProblem_in_cube I A buying rental x hx
  refine {
    flow := fun i p => x (.inl (i, p))
    opening := fun v a => x (.inr (.inl ⟨v, a⟩))
    usage := fun i v a => x (.inr (.inr (i, ⟨v, a⟩)))
    flow_nonneg := fun i p => (hbox (.inl (i, p))).1
    flow_unit := ?_
    flow_forbidden := ?_
    opening_nonneg := fun v a => (hbox (.inr (.inl ⟨v, a⟩))).1
    usage_nonneg := fun i v a => (hbox (.inr (.inr (i, ⟨v, a⟩)))).1
    capacity := ?_
    throughput := ?_
    opening_total := ?_ }
  · intro i
    have hlo := hx (.inr (.inl (false, i)))
    have hhi := hx (.inr (.inl (true, i)))
    simp only [linearProblem, Bool.false_eq_true, ↓reduceIte, LinearMap.smul_apply,
      smul_eq_mul, unitMap, LinearMap.sum_apply, flowMap, LinearMap.proj_apply,
      neg_one_mul, one_mul] at hlo hhi
    linarith
  · intro i p hp
    have hu := hx (.inr (.inr (.inl (i, p))))
    simp only [linearProblem, hp, Bool.false_eq_true, ↓reduceIte, flowMap,
      LinearMap.proj_apply] at hu
    exact le_antisymm hu (hbox (.inl (i, p))).1
  · intro i v a
    have hu := hx (.inr (.inr (.inr (.inr (.inl (i, ⟨v, a⟩))))))
    simpa [linearProblem, usageMap, openingMap] using hu
  · intro i v
    have hlo := hx (.inr (.inr (.inr (.inl (false, i, v)))))
    have hhi := hx (.inr (.inr (.inr (.inl (true, i, v)))))
    simp only [linearProblem, Bool.false_eq_true, ↓reduceIte, LinearMap.smul_apply,
      smul_eq_mul, neg_one_mul, one_mul] at hlo hhi
    have he : throughputMap I A i v x = 0 := by linarith
    simp only [throughputMap, LinearMap.sub_apply, LinearMap.sum_apply] at he
    have hsum : (∑ p, (if v ∈ I.uses p then flowMap I A i p else 0) x) =
        ∑ p, if v ∈ I.uses p then x (.inl (i, p)) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> rfl
    rw [hsum] at he
    exact sub_eq_zero.mp he
  · intro v
    have hu := hx (.inr (.inr (.inr (.inr (.inr v)))))
    simpa [linearProblem, openingMap, LinearMap.sum_apply] using hu

@[simp] theorem ofCoordinates_coordinates (x : Coordinate I A)
    (hx : (linearProblem I A buying rental).Feasible x) :
    (ofCoordinates I A buying rental x hx).coordinates = x := by
  funext c
  cases c with
  | inl ip => rfl
  | inr c => cases c <;> rfl

theorem ofCoordinates_cost (x : Coordinate I A)
    (hx : (linearProblem I A buying rental).Feasible x) :
    (ofCoordinates I A buying rental x hx).cost buying rental =
      (linearProblem I A buying rental).objective x := by
  rw [← (ofCoordinates I A buying rental x hx).objective_coordinates buying rental,
    ofCoordinates_coordinates]

/-- The finite rational menu LP has a genuine feasible minimizer, constructed
from the rational active-set minimum-attainment theorem. -/
theorem minimum_attained (seed : GlobalMenuSolution I A) :
    ∃ optimum : GlobalMenuSolution I A,
      ∀ other : GlobalMenuSolution I A, optimum.cost buying rental ≤ other.cost buying rental := by
  classical
  obtain ⟨x, hx, hmin⟩ := RationalLP.Problem.minimum_attained (linearProblem I A buying rental)
    (linearProblem_in_cube I A buying rental)
    ⟨seed.coordinates, seed.coordinates_feasible buying rental⟩
  refine ⟨ofCoordinates I A buying rental x hx, ?_⟩
  intro other
  rw [ofCoordinates_cost, ← other.objective_coordinates buying rental]
  exact hmin other.coordinates (other.coordinates_feasible buying rental)

/-- A feasible natural-LP routing and one option at every resource suffice to
obtain an exact global finite-menu optimum. -/
theorem minimum_from_fractional (f : I.FractionalSolution) (hf : I.Feasible f)
    (pick : ∀ v, A v) :
    ∃ optimum : GlobalMenuSolution I A,
      ∀ other : GlobalMenuSolution I A, optimum.cost buying rental ≤ other.cost buying rental :=
  minimum_attained I A buying rental (GlobalMenuSolution.ofFractional I A f hf pick)

end GlobalMenuLP
end BuyAtBulkTight.Tariff
