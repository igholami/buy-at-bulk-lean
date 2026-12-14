import BuyAtBulkTight.Tariff.GlobalMenuLP
import BuyAtBulkTight.Tariff.RationalRealLP

set_option autoImplicit false

/-! The finite-menu LP over all real path flows, with an attained rational optimum. -/
noncomputable section
namespace BuyAtBulkTight.Tariff
open BuyAtBulk
open scoped BigOperators

structure RealGlobalMenuSolution (I : Instance) (A : Fin I.resourceCount → Type)
    [∀ v, Fintype (A v)] where
  flow : Fin I.requestCount → Fin I.pathCount → ℝ
  opening : (v : Fin I.resourceCount) → A v → ℝ
  usage : Fin I.requestCount → (v : Fin I.resourceCount) → A v → ℝ
  flow_nonneg : ∀ i p, 0 ≤ flow i p
  flow_unit : ∀ i, ∑ p, flow i p = 1
  flow_forbidden : ∀ i p, I.allowed i p = false → flow i p = 0
  opening_nonneg : ∀ v a, 0 ≤ opening v a
  usage_nonneg : ∀ i v a, 0 ≤ usage i v a
  capacity : ∀ i v a, usage i v a ≤ opening v a
  throughput : ∀ i v, (∑ a, usage i v a) =
    ∑ p, if v ∈ I.uses p then flow i p else 0
  opening_total : ∀ v, ∑ a, opening v a ≤ 1

namespace RealGlobalMenuSolution
variable {I : Instance} {A : Fin I.resourceCount → Type} [∀ v, Fintype (A v)]
    (S : RealGlobalMenuSolution I A)
open GlobalMenuLP RationalRealLP

def cost (buying rental : (v : Fin I.resourceCount) → A v → ℚ) : ℝ :=
  ∑ v, ∑ a, ((buying v a : ℝ) * S.opening v a +
    (rental v a : ℝ) * (∑ i, (I.demand i : ℝ) * S.usage i v a))

theorem flow_le_one (i : Fin I.requestCount) (p : Fin I.pathCount) : S.flow i p ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := S.flow i)
    (fun q _ => S.flow_nonneg i q) (Finset.mem_univ p)
  rwa [S.flow_unit i] at h

theorem opening_le_one (v : Fin I.resourceCount) (a : A v) : S.opening v a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => S.opening_nonneg v b) (Finset.mem_univ a)).trans
    (S.opening_total v)

theorem usage_le_one (i : Fin I.requestCount) (v : Fin I.resourceCount) (a : A v) :
    S.usage i v a ≤ 1 := (S.capacity i v a).trans (S.opening_le_one v a)

def coordinates : VariableIndex I A → ℝ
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
    realEval (unitMap I A i) S.coordinates = 1 := by
  simpa [unitMap, flowMap, coordinates] using S.flow_unit i

theorem throughputMap_coordinates (i : Fin I.requestCount) (v : Fin I.resourceCount) :
    realEval (throughputMap I A i v) S.coordinates = 0 := by
  simp only [throughputMap, realEval_sub, realEval_sum, usageMap, realEval_proj, coordinates]
  have hsum : (∑ p, realEval (if v ∈ I.uses p then flowMap I A i p else 0) S.coordinates) =
      ∑ p, if v ∈ I.uses p then S.flow i p else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp [flowMap, coordinates]
  rw [hsum, S.throughput, sub_self]

theorem coordinates_feasible (buying rental : (v : Fin I.resourceCount) → A v → ℚ) :
    RationalRealLP.RealFeasible (linearProblem I A buying rental) S.coordinates := by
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
      cases positive <;> simp [linearProblem, S.unitMap_coordinates]
    | inr c => cases c with
      | inl ip =>
        rcases ip with ⟨i, p⟩
        cases hp : I.allowed i p
        · simp [linearProblem, hp, flowMap, coordinates, S.flow_forbidden i p hp]
        · simp [linearProblem, hp]
      | inr c => cases c with
        | inl biv =>
          rcases biv with ⟨positive, i, v⟩
          cases positive <;> simp [linearProblem, S.throughputMap_coordinates]
        | inr c => cases c with
          | inl iva =>
            rcases iva with ⟨i, v, a⟩
            simpa [linearProblem, usageMap, openingMap, coordinates] using S.capacity i v a
          | inr v =>
            simpa [linearProblem, openingMap, coordinates] using S.opening_total v

theorem objective_coordinates (buying rental : (v : Fin I.resourceCount) → A v → ℚ) :
    realEval (linearProblem I A buying rental).objective S.coordinates = S.cost buying rental := by
  simp [linearProblem, openingMap, usageMap, coordinates, cost]

end RealGlobalMenuSolution

namespace GlobalMenuSolution
variable {I : Instance} {A : Fin I.resourceCount → Type} [∀ v, Fintype (A v)]
    (S : GlobalMenuSolution I A)

/-- Rational feasible points are real feasible points of exactly the same LP. -/
def toReal : RealGlobalMenuSolution I A where
  flow i p := S.flow i p
  opening v a := S.opening v a
  usage i v a := S.usage i v a
  flow_nonneg i p := by exact_mod_cast S.flow_nonneg i p
  flow_unit i := by exact_mod_cast S.flow_unit i
  flow_forbidden i p hp := by simp [S.flow_forbidden i p hp]
  opening_nonneg v a := by exact_mod_cast S.opening_nonneg v a
  usage_nonneg i v a := by exact_mod_cast S.usage_nonneg i v a
  capacity i v a := by exact_mod_cast S.capacity i v a
  throughput i v := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (S.throughput i v)
    push_cast at h
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp
  opening_total v := by exact_mod_cast S.opening_total v

@[simp] theorem toReal_cost (buying rental : (v : Fin I.resourceCount) → A v → ℚ) :
    S.toReal.cost buying rental = (S.cost buying rental : ℝ) := by
  simp [toReal, RealGlobalMenuSolution.cost, cost]

end GlobalMenuSolution

namespace GlobalMenuLP
variable (I : Instance) (A : Fin I.resourceCount → Type) [∀ v, Fintype (A v)]
variable (buying rental : (v : Fin I.resourceCount) → A v → ℚ)

/-- A true rational menu minimizer is a lower bound for every feasible real
path-flow/opening/usage solution. The real comparison introduces no new oracle. -/
theorem minimum_le_real (S : GlobalMenuSolution I A)
    (minimum : ∀ other : GlobalMenuSolution I A,
      S.cost buying rental ≤ other.cost buying rental)
    (X : RealGlobalMenuSolution I A) :
    (S.cost buying rental : ℝ) ≤ X.cost buying rental := by
  have h := RationalRealLP.minimum_le_real (linearProblem I A buying rental)
    S.coordinates (S.coordinates_feasible buying rental)
    (linearProblem_in_cube I A buying rental) (by
      intro z hz
      rw [S.objective_coordinates, ← ofCoordinates_cost I A buying rental z hz]
      exact minimum (ofCoordinates I A buying rental z hz))
    X.coordinates (X.coordinates_feasible buying rental) X.coordinate_bounds
  rwa [S.objective_coordinates, X.objective_coordinates] at h

/-- The global rational minimum is also a minimum value among all real feasible
menu solutions. This statement quantifies over unrestricted real path flows. -/
theorem minimum_attained_real (seed : GlobalMenuSolution I A) :
    ∃ optimum : GlobalMenuSolution I A,
      (∀ other : GlobalMenuSolution I A,
        optimum.cost buying rental ≤ other.cost buying rental) ∧
      (∀ other : RealGlobalMenuSolution I A,
        (optimum.cost buying rental : ℝ) ≤ other.cost buying rental) := by
  obtain ⟨optimum, hmin⟩ := minimum_attained I A buying rental seed
  exact ⟨optimum, hmin, fun X => minimum_le_real I A buying rental optimum hmin X⟩

end GlobalMenuLP
end BuyAtBulkTight.Tariff
