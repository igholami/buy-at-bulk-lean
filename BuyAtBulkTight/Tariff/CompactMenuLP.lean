import BuyAtBulkTight.Tariff.CompactMenuFlow
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! The finite-menu compact LP of Section 14. Its variables consist only of
option openings, per-request option usages, node throughputs, and directed
transport arcs. The size formulas count these actual coordinates and all
inequalities; no path universe occurs in either index. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.CompactMenu
open BuyAtBulk
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V]

abbrev OptionIndex (A : V → Type) := (v : V) × A v
abbrev VariableIndex (h : ℕ) (A : V → Type) :=
  OptionIndex A ⊕ ((Fin h × OptionIndex A) ⊕
    ((Fin h × V) ⊕ (Fin h × V × V)))
abbrev Coordinate (h : ℕ) (A : V → Type) := VariableIndex h A → ℚ
abbrev ConstraintIndex (h : ℕ) (A : V → Type) :=
  (Bool × VariableIndex h A) ⊕ ((Fin h × OptionIndex A) ⊕
    ((Bool × Fin h × V) ⊕
    (((Bool × Bool) × (Fin h × V)) ⊕ ((Fin h × V × V) ⊕ V))))

variable (h : ℕ) (A : V → Type) [∀ v, Fintype (A v)]

theorem variable_count : Fintype.card (VariableIndex h A) =
    (∑ v, Fintype.card (A v)) + h *
      ((∑ v, Fintype.card (A v)) + Fintype.card V + Fintype.card V ^ 2) := by
  simp [VariableIndex, OptionIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]
  ring

theorem constraint_count : Fintype.card (ConstraintIndex h A) =
    2*(∑ v, Fintype.card (A v)) + 3*h*(∑ v, Fintype.card (A v)) +
      8*h*Fintype.card V + 3*h*Fintype.card V ^ 2 + Fintype.card V := by
  simp [ConstraintIndex, VariableIndex, OptionIndex, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_sigma]
  ring

def openingMap (v : V) (a : A v) : Coordinate h A →ₗ[ℚ] ℚ :=
  LinearMap.proj (.inl ⟨v, a⟩)
def usageMap (i : Fin h) (v : V) (a : A v) : Coordinate h A →ₗ[ℚ] ℚ :=
  LinearMap.proj (.inr (.inl (i, ⟨v, a⟩)))
def nodeMap (i : Fin h) (v : V) : Coordinate h A →ₗ[ℚ] ℚ :=
  LinearMap.proj (.inr (.inr (.inl (i, v))))
def transportMap (i : Fin h) (u v : V) : Coordinate h A →ₗ[ℚ] ℚ :=
  LinearMap.proj (.inr (.inr (.inr (i, u, v))))
def throughputMap (i : Fin h) (v : V) : Coordinate h A →ₗ[ℚ] ℚ :=
  (∑ a, usageMap h A i v a) - nodeMap h A i v
def balanceMap (incoming : Bool) (i : Fin h) (v : V) : Coordinate h A →ₗ[ℚ] ℚ :=
  if incoming then nodeMap h A i v - ∑ u, transportMap h A i u v
  else (∑ u, transportMap h A i v u) - nodeMap h A i v

variable {h A} {G : SimpleGraph V} (D : Data G h)

def balanceBound (incoming : Bool) (i : Fin h) (v : V) : ℚ :=
  if incoming then (if D.source i = v then 1 else 0)
  else -(if D.target i = v then 1 else 0)

def linearProblem (A : V → Type) [∀ v, Fintype (A v)]
    (buying rental : (v : V) → A v → ℚ) :
    RationalLP.Problem (VariableIndex h A) (ConstraintIndex h A) where
  row
    | .inl (upper, c) => if upper then LinearMap.proj c else -LinearMap.proj c
    | .inr (.inl (i, ⟨v, a⟩)) => usageMap h A i v a - openingMap h A v a
    | .inr (.inr (.inl (positive, i, v))) =>
      (if positive then (1 : ℚ) else -1) • throughputMap h A i v
    | .inr (.inr (.inr (.inl ((positive, incoming), (i, v))))) =>
      (if positive then (1 : ℚ) else -1) • balanceMap h A incoming i v
    | .inr (.inr (.inr (.inr (.inl (i, u, v))))) =>
      if G.Adj u v then 0 else transportMap h A i u v
    | .inr (.inr (.inr (.inr (.inr v)))) => ∑ a, openingMap h A v a
  bound
    | .inl (upper, _) => if upper then 1 else 0
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (.inl ((positive, incoming), (i, v))))) =>
      (if positive then (1 : ℚ) else -1) * balanceBound D incoming i v
    | .inr (.inr (.inr (.inr (.inl _)))) => 0
    | .inr (.inr (.inr (.inr (.inr _)))) => 1
  objective := ∑ v, ∑ a, (buying v a • openingMap h A v a +
    rental v a • (∑ i, D.demand i • usageMap h A i v a))

theorem linearProblem_in_cube (buying rental : (v : V) → A v → ℚ) :
    (linearProblem D A buying rental).InUnitCube := by
  intro x hx c
  have low := hx (.inl (false, c))
  have high := hx (.inl (true, c))
  simpa only [linearProblem, Bool.false_eq_true, ↓reduceIte,
    LinearMap.neg_apply, LinearMap.proj_apply, neg_nonpos] using And.intro low high

namespace Solution
variable {D} (S : Solution D A)

def coordinates : Coordinate h A
  | .inl ⟨v, a⟩ => S.opening v a
  | .inr (.inl (i, ⟨v, a⟩)) => S.usage i v a
  | .inr (.inr (.inl (i, v))) => S.node i v
  | .inr (.inr (.inr (i, u, v))) => S.transport i u v

theorem opening_le_one (v : V) (a : A v) : S.opening v a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => S.opening_nonneg v b) (Finset.mem_univ a)).trans
    (S.opening_total v)

theorem coordinate_bounds (c : VariableIndex h A) :
    0 ≤ S.coordinates c ∧ S.coordinates c ≤ 1 := by
  rcases c with ⟨v, a⟩ | ⟨i, v, a⟩ | ⟨i, v⟩ | ⟨i, u, v⟩
  · exact ⟨S.opening_nonneg v a, S.opening_le_one v a⟩
  · exact ⟨S.usage_nonneg i v a, (S.capacity i v a).trans (S.opening_le_one v a)⟩
  · exact ⟨S.node_nonneg i v, S.node_le_one i v⟩
  · exact ⟨S.transport_nonneg i u v, S.toCompact.transport_le_one i u v⟩

theorem throughputMap_coordinates (i : Fin h) (v : V) :
    throughputMap h A i v S.coordinates = 0 := by
  simp only [throughputMap, LinearMap.sub_apply, LinearMap.sum_apply,
    usageMap, nodeMap, LinearMap.proj_apply, coordinates, S.throughput, sub_self]

theorem balanceMap_coordinates (incoming : Bool) (i : Fin h) (v : V) :
    balanceMap h A incoming i v S.coordinates = balanceBound D incoming i v := by
  cases incoming
  · simpa [balanceMap, balanceBound, nodeMap, transportMap, coordinates,
      LinearMap.sum_apply] using S.outgoing_balance i v
  · simpa [balanceMap, balanceBound, nodeMap, transportMap, coordinates,
      LinearMap.sum_apply] using S.incoming_balance i v

theorem coordinates_feasible (buying rental : (v : V) → A v → ℚ) :
    (linearProblem D A buying rental).Feasible S.coordinates := by
  intro c
  rcases c with ⟨upper, c⟩ | ⟨i, v, a⟩ | ⟨positive, i, v⟩ |
    ⟨⟨positive, incoming⟩, i, v⟩ | ⟨i, u, v⟩ | v
  · cases upper
    · simpa [linearProblem] using (S.coordinate_bounds c).1
    · simpa [linearProblem] using (S.coordinate_bounds c).2
  · simpa [linearProblem, usageMap, openingMap, coordinates] using S.capacity i v a
  · cases positive <;>
      simp [linearProblem, S.throughputMap_coordinates, LinearMap.smul_apply]
  · simp only [linearProblem, LinearMap.smul_apply, smul_eq_mul,
      S.balanceMap_coordinates, le_refl]
  · by_cases edge : G.Adj u v
    · simp [linearProblem, edge]
    · simp [linearProblem, edge, transportMap, coordinates, S.transport_nonedge i u v edge]
  · simpa [linearProblem, LinearMap.sum_apply, openingMap, coordinates] using S.opening_total v

theorem objective_coordinates (buying rental : (v : V) → A v → ℚ) :
    (linearProblem D A buying rental).objective S.coordinates = S.cost buying rental := by
  simp only [linearProblem, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, openingMap, usageMap,
    LinearMap.proj_apply, coordinates, cost, Finset.mul_sum]

end Solution

variable (buying rental : (v : V) → A v → ℚ)

theorem throughput_of_feasible (x : Coordinate h A)
    (hx : (linearProblem D A buying rental).Feasible x) (i : Fin h) (v : V) :
    throughputMap h A i v x = 0 := by
  have pos := hx (.inr (.inr (.inl (true, i, v))))
  have neg := hx (.inr (.inr (.inl (false, i, v))))
  simp only [linearProblem, Bool.false_eq_true, ↓reduceIte, LinearMap.smul_apply,
    smul_eq_mul, one_mul, neg_one_mul] at pos neg
  linarith

theorem balance_of_feasible (x : Coordinate h A)
    (hx : (linearProblem D A buying rental).Feasible x)
    (incoming : Bool) (i : Fin h) (v : V) :
    balanceMap h A incoming i v x = balanceBound D incoming i v := by
  have pos := hx (.inr (.inr (.inr (.inl ((true, incoming), (i, v))))))
  have neg := hx (.inr (.inr (.inr (.inl ((false, incoming), (i, v))))))
  simp only [linearProblem, Bool.false_eq_true, ↓reduceIte, LinearMap.smul_apply,
    smul_eq_mul, one_mul, neg_one_mul] at pos neg
  linarith

def ofCoordinates (x : Coordinate h A)
    (hx : (linearProblem D A buying rental).Feasible x) : Solution D A where
  opening v a := openingMap h A v a x
  usage i v a := usageMap h A i v a x
  node i v := nodeMap h A i v x
  transport i u v := transportMap h A i u v x
  opening_nonneg v a := (linearProblem_in_cube D buying rental x hx (.inl ⟨v, a⟩)).1
  opening_total v := by
    have hv := hx (.inr (.inr (.inr (.inr (.inr v)))))
    simpa only [linearProblem, LinearMap.sum_apply] using hv
  usage_nonneg i v a :=
    (linearProblem_in_cube D buying rental x hx (.inr (.inl (i, ⟨v, a⟩)))).1
  capacity i v a := by
    have hi := hx (.inr (.inl (i, ⟨v, a⟩)))
    simpa only [linearProblem, LinearMap.sub_apply, sub_nonpos] using hi
  throughput i v := by
    have hi := throughput_of_feasible D buying rental x hx i v
    simpa only [throughputMap, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero] using hi
  transport_nonneg i u v :=
    (linearProblem_in_cube D buying rental x hx (.inr (.inr (.inr (i, u, v))))).1
  transport_nonedge i u v nonedge := by
    have hi := hx (.inr (.inr (.inr (.inr (.inl (i, u, v))))))
    simp only [linearProblem, nonedge, ↓reduceIte] at hi
    exact le_antisymm hi
      (linearProblem_in_cube D buying rental x hx (.inr (.inr (.inr (i, u, v))))).1
  incoming_balance i v := by
    simpa [balanceMap, balanceBound, LinearMap.sum_apply] using
      balance_of_feasible D buying rental x hx true i v
  outgoing_balance i v := by
    simpa [balanceMap, balanceBound, LinearMap.sum_apply] using
      balance_of_feasible D buying rental x hx false i v

theorem ofCoordinates_coordinates (x : Coordinate h A)
    (hx : (linearProblem D A buying rental).Feasible x) :
    (ofCoordinates D buying rental x hx).coordinates = x := by
  funext c
  rcases c with ⟨v, a⟩ | ⟨i, v, a⟩ | ⟨i, v⟩ | ⟨i, u, v⟩ <;> rfl

theorem ofCoordinates_cost (x : Coordinate h A)
    (hx : (linearProblem D A buying rental).Feasible x) :
    (ofCoordinates D buying rental x hx).cost buying rental =
      (linearProblem D A buying rental).objective x := by
  rw [← Solution.objective_coordinates, ofCoordinates_coordinates]

/-- Exact finite-dimensional optimum correspondence. The separate algorithmic
refinement must run the optimizer on this compact matrix. -/
theorem compact_minimum_attained (seed : Solution D A) :
    ∃ best : Solution D A, ∀ other : Solution D A,
      best.cost buying rental ≤ other.cost buying rental := by
  obtain ⟨x, hx, minimum⟩ := (linearProblem D A buying rental).minimum_attained
    (linearProblem_in_cube D buying rental)
    ⟨seed.coordinates, seed.coordinates_feasible buying rental⟩
  refine ⟨ofCoordinates D buying rental x hx, ?_⟩
  intro other
  rw [ofCoordinates_cost, ← other.objective_coordinates]
  exact minimum other.coordinates (other.coordinates_feasible buying rental)

end BuyAtBulkTight.Tariff.CompactMenu

#print axioms BuyAtBulkTight.Tariff.CompactMenu.variable_count
#print axioms BuyAtBulkTight.Tariff.CompactMenu.constraint_count
#print axioms BuyAtBulkTight.Tariff.CompactMenu.ofCoordinates_cost
#print axioms BuyAtBulkTight.Tariff.CompactMenu.compact_minimum_attained
