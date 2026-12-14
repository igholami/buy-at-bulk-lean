import BuyAtBulkTight.Solver.NetworkEncoding
import Mathlib.Logic.Relation

set_option autoImplicit false

/-!
# Lexicographic integral-flow perturbation

For `m` arc slots with capacities at most `U`, replacing each integral cost
`c` by `(U*m+1)*c+1` first minimizes the original integral objective and then
total arc use. Original optimality against all real feasible flows follows
from the proved existence of an integral original optimum. Nonnegative
original costs make every perturbed arc strictly positive, forcing the actual
optimal flow's positive support to be acyclic.

This is the perturbation in Lemma 20 of `paper/tight/buy_at_bulk_tight.tex`,
with `U=2*M`. All optima below are obtained from the existing proved finite
network theorem; no solver or running-time assumption is introduced.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.FiniteNetwork

open scoped BigOperators

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

def perturbationScale (_N : FiniteNetwork V A) (U : ℕ) : ℕ := U * Fintype.card A + 1

/-- Same demands, endpoints, and capacities; only costs are perturbed. -/
def perturbed (U : ℕ) : FiniteNetwork V A :=
  { N with cost := fun a => (N.perturbationScale U : ℤ) * N.cost a + 1 }

def integerObjective (g : A → ℤ) : ℤ := ∑ a, N.cost a * g a

def totalArcUse (_N : FiniteNetwork V A) (g : A → ℤ) : ℤ := ∑ a, g a

omit [Fintype V] in
@[simp] theorem perturbed_feasible (U : ℕ) (f : A → ℝ) :
    (N.perturbed U).Feasible f ↔ N.Feasible f := Iff.rfl

omit [Fintype V] in
theorem integerObjective_cast (g : A → ℤ) :
    (N.integerObjective g : ℝ) = N.objective (fun a => (g a : ℝ)) := by
  simp [integerObjective, objective]

omit [Fintype V] in
theorem perturbed_integerObjective (U : ℕ) (g : A → ℤ) :
    (N.perturbed U).integerObjective g =
      (N.perturbationScale U : ℤ) * N.integerObjective g + N.totalArcUse g := by
  simp only [integerObjective, totalArcUse, perturbed, add_mul, one_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

omit [Fintype V] in
theorem totalArcUse_bounds (U : ℕ) (lower : ∀ a, N.lower a = 0)
    (upper : ∀ a, N.upper a ≤ (U : ℤ)) (g : A → ℤ)
    (feasible : N.Feasible (fun a => (g a : ℝ))) :
    0 ≤ N.totalArcUse g ∧ N.totalArcUse g ≤ (U * Fintype.card A : ℕ) := by
  have point : ∀ a, 0 ≤ g a ∧ g a ≤ (U : ℤ) := by
    intro a
    have hg := feasible.2 a
    rw [lower a, Int.cast_zero] at hg
    change 0 ≤ (g a : ℝ) ∧ (g a : ℝ) ≤ (N.upper a : ℝ) at hg
    constructor
    · exact_mod_cast hg.1
    · have hupper : g a ≤ N.upper a := by exact_mod_cast hg.2
      exact hupper.trans (upper a)
  constructor
  · exact Finset.sum_nonneg (fun a _ => (point a).1)
  · have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (point a).2)
    simpa only [totalArcUse, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul, mul_comm] using bound

omit [Fintype V] in
/-- The integral objective has priority over the bounded total-use tie break. -/
theorem perturbed_optimal_integral_comparison (U : ℕ)
    (lower : ∀ a, N.lower a = 0) (upper : ∀ a, N.upper a ≤ (U : ℤ))
    (g : A → ℤ) (optimal : (N.perturbed U).Optimal (fun a => (g a : ℝ)))
    (h : A → ℤ) (feasible : N.Feasible (fun a => (h a : ℝ))) :
    N.integerObjective g ≤ N.integerObjective h ∧
      (N.integerObjective g = N.integerObjective h → N.totalArcUse g ≤ N.totalArcUse h) := by
  have gfeasible : N.Feasible (fun a => (g a : ℝ)) := optimal.1
  have gb := N.totalArcUse_bounds U lower upper g gfeasible
  have hb := N.totalArcUse_bounds U lower upper h feasible
  have realComparison := optimal.2 (fun a => (h a : ℝ)) feasible
  rw [← (N.perturbed U).integerObjective_cast g,
    ← (N.perturbed U).integerObjective_cast h] at realComparison
  have comparison : (N.perturbed U).integerObjective g ≤
      (N.perturbed U).integerObjective h := by exact_mod_cast realComparison
  rw [N.perturbed_integerObjective, N.perturbed_integerObjective] at comparison
  have scale : (N.perturbationScale U : ℤ) = (U * Fintype.card A : ℕ) + 1 := by
    simp only [perturbationScale, Nat.cast_add, Nat.cast_one]
  have scale_nonneg : (0 : ℤ) ≤ N.perturbationScale U := Int.natCast_nonneg _
  constructor
  · by_contra not_le
    have gap : N.integerObjective h + 1 ≤ N.integerObjective g := by omega
    have weighted := mul_le_mul_of_nonneg_left gap scale_nonneg
    nlinarith only [comparison, weighted, gb.1, hb.2, scale]
  · intro equal
    rw [equal] at comparison
    omega

/-- The integral minimizer of the perturbed problem is optimal for the
unperturbed objective even against arbitrary real feasible competitors. -/
theorem original_optimal_of_perturbed (U : ℕ)
    (lower : ∀ a, N.lower a = 0) (upper : ∀ a, N.upper a ≤ (U : ℤ))
    (g : A → ℤ) (optimal : (N.perturbed U).Optimal (fun a => (g a : ℝ))) :
    N.Optimal (fun a => (g a : ℝ)) := by
  have feasible : N.Feasible (fun a => (g a : ℝ)) := optimal.1
  obtain ⟨h, best⟩ := N.exists_integral_optimum ⟨_, feasible⟩
  have comparison := (N.perturbed_optimal_integral_comparison U lower upper
    g optimal h best.1).1
  have realComparison : N.objective (fun a => (g a : ℝ)) ≤
      N.objective (fun a => (h a : ℝ)) := by
    rw [← N.integerObjective_cast, ← N.integerObjective_cast]
    exact_mod_cast comparison
  exact ⟨feasible, fun f hf => realComparison.trans (best.2 f hf)⟩

/-- A positive arc retains its actual identity and endpoints. -/
def PositiveArc (f : A → ℝ) (u v : V) : Prop :=
  ∃ a, N.tail a = u ∧ N.head a = v ∧ 0 < f a

/-- No nonempty directed closed chain lies in the positive-flow support. -/
def SupportAcyclic (f : A → ℝ) : Prop :=
  ∀ v, ¬ Relation.TransGen (N.PositiveArc f) v v

omit [Fintype V] [Fintype A] in
theorem supportAcyclic_of_strict_potential (f : A → ℝ) (y : V → ℤ)
    (decreases : ∀ a, 0 < f a → y (N.head a) < y (N.tail a)) : N.SupportAcyclic f := by
  have chain {u v : V} (h : Relation.TransGen (N.PositiveArc f) u v) : y v < y u := by
    induction h using Relation.TransGen.trans_induction_on with
    | single edge =>
      obtain ⟨a, tail, head, positive⟩ := edge
      rw [← tail, ← head]
      exact decreases a positive
    | trans _ _ first second => exact lt_trans second first
  intro v cycle
  exact (lt_irrefl (y v)) (chain cycle)

/-- Strict perturbed costs exclude positive directed cycles in the actual
optimal flow. The reverse residual inequality supplies a decreasing potential. -/
theorem perturbed_optimal_support_acyclic (U : ℕ)
    (lower : ∀ a, N.lower a = 0) (costs : ∀ a, 0 ≤ N.cost a)
    (f : A → ℝ) (optimal : (N.perturbed U).Optimal f) : N.SupportAcyclic f := by
  obtain ⟨y, _, reverse⟩ := (N.perturbed U).exists_optimal_potential f optimal
  apply N.supportAcyclic_of_strict_potential f y
  intro a positive
  have used : ((N.perturbed U).lower a : ℝ) < f a := by
    simpa only [perturbed, lower a, Int.cast_zero] using positive
  have inequality := reverse a used
  have cost_nonnegative : 0 ≤ (N.perturbationScale U : ℤ) * N.cost a :=
    mul_nonneg (Int.natCast_nonneg _) (costs a)
  change (N.perturbationScale U : ℤ) * N.cost a + 1 ≤
    y (N.tail a) - y (N.head a) at inequality
  omega

omit [Fintype V] [Fintype A] in
theorem SupportAcyclic.mono {N : FiniteNetwork V A} {f g : A → ℝ}
    (acyclic : N.SupportAcyclic g)
    (support : ∀ u v, N.PositiveArc f u v → N.PositiveArc g u v) :
    N.SupportAcyclic f := by
  have transfer {u v : V} (chain : Relation.TransGen (N.PositiveArc f) u v) :
      Relation.TransGen (N.PositiveArc g) u v := by
    induction chain using Relation.TransGen.trans_induction_on with
    | single edge => exact Relation.TransGen.single (support _ _ edge)
    | trans _ _ first second => exact Relation.TransGen.trans first second
  intro v cycle
  exact acyclic v (transfer cycle)

omit [Fintype V] in
theorem perturbed_cost_natAbs_le (U C : ℕ)
    (costs : ∀ a, (N.cost a).natAbs ≤ C) (a : A) :
    ((N.perturbed U).cost a).natAbs ≤ N.perturbationScale U * C + 1 := by
  have triangle := Int.natAbs_add_le ((N.perturbationScale U : ℤ) * N.cost a) 1
  have product := Nat.mul_le_mul_left (N.perturbationScale U) (costs a)
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at triangle
  change (((N.perturbationScale U : ℤ) * N.cost a) + 1).natAbs ≤ _
  omega

omit [Fintype V] in
theorem perturbed_cost_bits_le (U C : ℕ)
    (costs : ∀ a, (N.cost a).natAbs ≤ C) (a : A) :
    MinCostFlow.intBits ((N.perturbed U).cost a) ≤
      Nat.log 2 (N.perturbationScale U * C + 1) + 2 := by
  exact Nat.add_le_add_right (Nat.log_mono_right (N.perturbed_cost_natAbs_le U C costs a)) 2

/-- A feasible input supplies the actual integral perturbed optimum, its
original real optimality, and acyclicity of its positive support. -/
theorem exists_integral_perturbed_optimum (U : ℕ)
    (lower : ∀ a, N.lower a = 0) (upper : ∀ a, N.upper a ≤ (U : ℤ))
    (costs : ∀ a, 0 ≤ N.cost a) (seed : ∃ f : A → ℝ, N.Feasible f) :
    ∃ g : A → ℤ, (N.perturbed U).Optimal (fun a => (g a : ℝ)) ∧
      N.Optimal (fun a => (g a : ℝ)) ∧ N.SupportAcyclic (fun a => (g a : ℝ)) := by
  obtain ⟨f, feasible⟩ := seed
  obtain ⟨g, optimal⟩ := (N.perturbed U).exists_integral_optimum ⟨f, feasible⟩
  exact ⟨g, optimal, N.original_optimal_of_perturbed U lower upper g optimal,
    N.perturbed_optimal_support_acyclic U lower costs _ optimal⟩

end BuyAtBulkTight.Solver.FiniteNetwork

#print axioms BuyAtBulkTight.Solver.FiniteNetwork.exists_integral_perturbed_optimum
