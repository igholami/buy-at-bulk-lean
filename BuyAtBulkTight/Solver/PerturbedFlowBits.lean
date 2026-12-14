import BuyAtBulkTight.Solver.PerturbedFlowSplit

set_option autoImplicit false

/-!
# Bit magnitudes of the perturbed flow's extracted paths

The actual path distribution obtained from the perturbed integral witness
has natural numerators at its original denominator `M`. Those numerators
sum to `M`; hence every positive path has mass at least `1/M`, each numerator
is at most `M`, and there are at most `M` positive paths. The normalized
rational code for each mass uses at most `2*M.size+2` bits, by the existing
proved rational-code bound. These are representation-size statements, not
running-time estimates.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential

open scoped BigOperators

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
local instance perturbedBitsDecEq : DecidableEq V := Classical.decEq _
local instance perturbedBitsDecRel : DecidableRel G.Adj := Classical.decRel _

namespace PerturbedPathSolution

variable {M : ℕ} {x : V → ℝ} {buying rental : V → ℤ}
variable (S : PerturbedPathSolution G M x buying rental s t)

/-- The natural numerator supplied by the extraction's exact grid theorem. -/
def pathNumerator (p : G.Path s t) : ℕ := Classical.choose (S.onGrid p)

theorem pathNumerator_value (p : G.Path s t) :
    S.paths.mass p = (S.pathNumerator p : ℝ) / M := Classical.choose_spec (S.onGrid p)

theorem pathNumerator_cast (hM : 0 < M) (p : G.Path s t) :
    (S.pathNumerator p : ℝ) = (M : ℝ) * S.paths.mass p := by
  have nonzero : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  rw [S.pathNumerator_value, mul_div_cancel₀ _ nonzero]

theorem pathNumerator_zero_iff (hM : 0 < M) (p : G.Path s t) :
    S.pathNumerator p = 0 ↔ S.paths.mass p = 0 := by
  constructor
  · intro zero
    rw [S.pathNumerator_value, zero, Nat.cast_zero, zero_div]
  · intro zero
    have equality := S.pathNumerator_cast hM p
    rw [zero, mul_zero] at equality
    exact_mod_cast equality

theorem pathNumerator_le (hM : 0 < M) (p : G.Path s t) : S.pathNumerator p ≤ M := by
  have mass_le : S.paths.mass p ≤ 1 := by
    rw [← S.paths.unit]
    exact Finset.single_le_sum (fun q _ => S.paths.nonneg q) (Finset.mem_univ p)
  have real_bound : (S.pathNumerator p : ℝ) ≤ M := by
    rw [S.pathNumerator_cast hM p]
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  exact_mod_cast real_bound

theorem pathNumerator_total (hM : 0 < M) : ∑ p, S.pathNumerator p = M := by
  have total : (∑ p, (S.pathNumerator p : ℝ)) = M := by
    simp_rw [S.pathNumerator_cast hM]
    rw [← Finset.mul_sum, S.paths.unit, mul_one]
  exact_mod_cast total

theorem pathNumerator_bits (hM : 0 < M) (p : G.Path s t) :
    (S.pathNumerator p).size ≤ M.size := Nat.size_le_size (S.pathNumerator_le hM p)

/-- Every nonzero path receives at least one unit of the fixed integer scale. -/
theorem positive_mass_lower (hM : 0 < M) (p : G.Path s t)
    (positive : S.paths.mass p ≠ 0) : 1 / (M : ℝ) ≤ S.paths.mass p := by
  have numerator_positive : 0 < S.pathNumerator p :=
    Nat.pos_of_ne_zero (fun zero => positive ((S.pathNumerator_zero_iff hM p).mp zero))
  rw [S.pathNumerator_value]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  exact_mod_cast numerator_positive

theorem positive_path_card_le_denominator (hM : 0 < M) :
    (Finset.univ.filter fun p => S.paths.mass p ≠ 0).card ≤ M := by
  let support := Finset.univ.filter fun p => S.paths.mass p ≠ 0
  have positive (p : G.Path s t) (member : p ∈ support) : 1 ≤ S.pathNumerator p := by
    have nonzero := (Finset.mem_filter.mp member).2
    exact Nat.pos_of_ne_zero (fun zero => nonzero ((S.pathNumerator_zero_iff hM p).mp zero))
  have count : support.card ≤ ∑ p ∈ support, S.pathNumerator p := by
    calc
      _ = ∑ _p ∈ support, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p member => positive p member)
  have all : (∑ p ∈ support, S.pathNumerator p) ≤ ∑ p, S.pathNumerator p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ support)
      (fun _ _ _ => Nat.zero_le _)
  exact count.trans (all.trans_eq (S.pathNumerator_total hM))

theorem positive_path_card_le (hM : 0 < M) :
    (Finset.univ.filter fun p => S.paths.mass p ≠ 0).card ≤
      min M (Fintype.card G.Dart + 1) :=
  le_min (S.positive_path_card_le_denominator hM) S.sparse

/-- This rational is exactly the extracted real mass, with denominator
dividing the same `M`; no common-denominator enlargement is performed. -/
def pathMassRat (p : G.Path s t) : ℚ := (S.pathNumerator p : ℚ) / M

theorem pathMassRat_value (p : G.Path s t) : (S.pathMassRat p : ℝ) = S.paths.mass p := by
  rw [S.pathNumerator_value]
  simp only [pathMassRat, Rat.cast_div, Rat.cast_natCast]

theorem pathMassRat_denominator (p : G.Path s t) :
    BuyAtBulk.Computation.FlowDecomposition.HasDenominator M (S.pathMassRat p) := by
  have denominator := Rat.den_dvd (S.pathNumerator p : ℤ) (M : ℤ)
  simpa only [pathMassRat, Rat.divInt_eq_div, Int.cast_natCast,
    Int.natCast_dvd_natCast] using denominator

theorem pathMassRat_bits (hM : 0 < M) (p : G.Path s t) :
    (BuyAtBulk.Computation.Rational.Code.ofRat (S.pathMassRat p)).bits ≤ 2 * M.size + 2 := by
  have positive : (0 : ℚ) < M := by exact_mod_cast hM
  have upper : S.pathMassRat p ≤ 1 := by
    apply (div_le_one positive).mpr
    exact_mod_cast S.pathNumerator_le hM p
  exact BuyAtBulk.Computation.FlowDecomposition.unit_bits_bound _ M hM
    (S.pathMassRat_denominator p) (div_nonneg (Nat.cast_nonneg _) positive.le) upper

/-- The actual integral optimum's coordinates fit the scaled capacities. -/
theorem integral_natAbs_le (hM : 0 < M) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) (e : SplitArc G) : (S.integral e).natAbs ≤ 2 * M := by
  have feasible := S.originalOptimal.1.2 e
  simp only [splitNetwork, Int.cast_zero] at feasible
  change 0 ≤ (S.integral e : ℝ) ∧ (S.integral e : ℝ) ≤ (splitCapacity G M x e : ℝ) at feasible
  have nonnegative : 0 ≤ S.integral e := by exact_mod_cast feasible.1
  have upper : S.integral e ≤ splitCapacity G M x e := by exact_mod_cast feasible.2
  have capacity := (splitCapacity_bounds_for_perturbation G hM x grid cap e).2
  have bound : ((S.integral e).natAbs : ℤ) ≤ (2 * M : ℕ) := by
    rw [Int.natAbs_of_nonneg nonnegative]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using upper.trans capacity
  exact_mod_cast bound

theorem integral_bits_le (hM : 0 < M) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) (e : SplitArc G) :
    MinCostFlow.intBits (S.integral e) ≤ Nat.log 2 (2 * M) + 2 :=
  Nat.add_le_add_right (Nat.log_mono_right (S.integral_natAbs_le hM grid cap e)) 2

end PerturbedPathSolution

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.PerturbedPathSolution.positive_path_card_le
#print axioms BuyAtBulkTight.Solver.Sequential.PerturbedPathSolution.pathMassRat_bits
