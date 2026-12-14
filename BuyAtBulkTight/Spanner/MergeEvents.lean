import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Actual finite meetings in the coalescing sweep

The inputs are the masses of the packets arriving at one meeting. The winner
is selected by finite maximization. `originCharge` is the number of links
charged by the paper's restart/retain-origin rule. The local growth inequality
is proved from the rule and the summed masses. This module does not construct
the graph links realizing these changes of origin.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators goldenRatio

namespace Meeting

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The mass after all arriving packets have coalesced. -/
def total (mass : ι → ℝ) : ℝ := ∑ i, mass i

/-- A largest arriving packet, chosen from the actual finite family. -/
noncomputable def winner (mass : ι → ℝ) : ι :=
  Classical.choose (Finset.univ.exists_max_image mass Finset.univ_nonempty)

theorem le_winner (mass : ι → ℝ) (i : ι) : mass i ≤ mass (winner mass) :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image mass Finset.univ_nonempty)).2 i (Finset.mem_univ i)

theorem le_total (mass : ι → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (i : ι) :
    mass i ≤ total mass :=
  Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)

theorem total_pos (mass : ι → ℝ) (positive : ∀ i, 0 < mass i) :
    0 < total mass :=
  (positive (Classical.choice ‹Nonempty ι›)).trans_le
    (le_total mass (fun i => (positive i).le) _)

theorem loser_add_winner_le_total (mass : ι → ℝ) (nonneg : ∀ i, 0 ≤ mass i)
    (i : ι) (loser : i ≠ winner mass) :
    mass i + mass (winner mass) ≤ total mass := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, winner mass} : Finset ι))
    (fun j _ _ => nonneg j)
  simpa [total, Finset.sum_pair loser] using h

/-- One link at a restart; zero for the retained winner; two for a loser. -/
noncomputable def originCharge (threshold : ℝ) (mass : ι → ℝ) (i : ι) : ℕ :=
  if threshold * mass (winner mass) ≤ total mass then 1
  else if i = winner mass then 0 else 2

theorem originCharge_le_two (threshold : ℝ) (mass : ι → ℝ) (i : ι) :
    originCharge threshold mass i ≤ 2 := by
  unfold originCharge
  split_ifs <;> norm_num

/-- The golden-ratio rule pays each charged link by mass growth. -/
theorem golden_mass_growth (mass : ι → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (i : ι) :
    φ ^ originCharge φ mass i * mass i ≤ total mass := by
  classical
  by_cases restart : φ * mass (winner mass) ≤ total mass
  · simp only [originCharge, if_pos restart, pow_one]
    exact (mul_le_mul_of_nonneg_left (le_winner mass i) Real.goldenRatio_pos.le).trans restart
  · by_cases retained : i = winner mass
    · simp only [originCharge, if_neg restart, if_pos retained, pow_zero, one_mul]
      exact le_total mass nonneg i
    · simp only [originCharge, if_neg restart, if_neg retained]
      have pair := loser_add_winner_le_total mass nonneg i retained
      have scaled : (φ + 1) * (mass i + mass (winner mass)) ≤
          (φ + 1) * total mass :=
        mul_le_mul_of_nonneg_left pair (by positivity)
      have growth : φ * total mass < (φ + 1) * mass (winner mass) := by
        calc
          φ * total mass < φ * (φ * mass (winner mass)) :=
            mul_lt_mul_of_pos_left (lt_of_not_ge restart) Real.goldenRatio_pos
          _ = (φ + 1) * mass (winner mass) := by
            rw [← mul_assoc, ← pow_two, Real.goldenRatio_sq]
      rw [Real.goldenRatio_sq]
      nlinarith

/-- With threshold two, every positive charge doubles the packet mass. -/
theorem binary_mass_growth (mass : ι → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (i : ι)
    (charged : 0 < originCharge 2 mass i) :
    2 * mass i ≤ total mass := by
  classical
  by_cases restart : 2 * mass (winner mass) ≤ total mass
  · exact (mul_le_mul_of_nonneg_left (le_winner mass i) (by norm_num)).trans restart
  · have loser : i ≠ winner mass := by
      intro retained
      simp [originCharge, restart, retained] at charged
    have pair := loser_add_winner_le_total mass nonneg i loser
    have maximal := le_winner mass i
    linarith

/-- A free coalescence represents a layer-boundary or root merge. It keeps
all child masses, but requires no additional change of origin. -/
noncomputable def branchCharge (threshold : ℝ) (free : Bool)
    (mass : ι → ℝ) (i : ι) : ℕ :=
  if free then 0 else originCharge threshold mass i

theorem branchCharge_le_two (threshold : ℝ) (free : Bool)
    (mass : ι → ℝ) (i : ι) : branchCharge threshold free mass i ≤ 2 := by
  cases free
  · exact originCharge_le_two threshold mass i
  · simp [branchCharge]

theorem branch_golden_growth (free : Bool) (mass : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) (i : ι) :
    φ ^ branchCharge φ free mass i * mass i ≤ total mass := by
  cases free
  · exact golden_mass_growth mass nonneg i
  · simpa [branchCharge] using le_total mass nonneg i

/-- Count a positive-charge meeting once, regardless of whether it costs
one or two links. -/
noncomputable def changeIndicator (free : Bool) (mass : ι → ℝ) (i : ι) : ℕ :=
  if 0 < branchCharge 2 free mass i then 1 else 0

theorem branchCharge_le_twice_indicator (free : Bool) (mass : ι → ℝ) (i : ι) :
    branchCharge 2 free mass i ≤ 2 * changeIndicator free mass i := by
  by_cases charged : 0 < branchCharge 2 free mass i
  · simpa [changeIndicator, charged] using branchCharge_le_two 2 free mass i
  · have zero : branchCharge 2 free mass i = 0 := Nat.eq_zero_of_not_pos charged
    simp [changeIndicator, charged, zero]

theorem branch_binary_growth (free : Bool) (mass : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) (i : ι) :
    (2 : ℝ) ^ changeIndicator free mass i * mass i ≤ total mass := by
  by_cases charged : 0 < branchCharge 2 free mass i
  · simp only [changeIndicator, if_pos charged, pow_one]
    cases free
    · exact binary_mass_growth mass nonneg i charged
    · simp [branchCharge] at charged
  · simpa [changeIndicator, charged] using le_total mass nonneg i

/-- The mass carried by every charged origin-change link. -/
noncomputable def weightedCharge (threshold : ℝ) (free : Bool) (mass : ι → ℝ) : ℝ :=
  ∑ i, mass i * (branchCharge threshold free mass i : ℝ)

theorem weightedCharge_nonneg (threshold : ℝ) (free : Bool) (mass : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) : 0 ≤ weightedCharge threshold free mass :=
  Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (Nat.cast_nonneg _)

@[simp] theorem weightedCharge_free (threshold : ℝ) (mass : ι → ℝ) :
    weightedCharge threshold true mass = 0 := by
  simp [weightedCharge, branchCharge]

/-- The logarithmic consequence of a cumulative multiplicative invariant. -/
theorem hops_le_log_ratio_base {base initial final : ℝ} {hops : ℕ}
    (base_gt_one : 1 < base) (initial_pos : 0 < initial)
    (growth : base ^ hops * initial ≤ final) :
    (hops : ℝ) ≤ Real.log (final / initial) / Real.log base := by
  have base_pos : 0 < base := lt_trans zero_lt_one base_gt_one
  have final_pos : 0 < final :=
    (mul_pos (pow_pos base_pos _) initial_pos).trans_le growth
  have logs := Real.log_le_log (mul_pos (pow_pos base_pos _) initial_pos) growth
  rw [Real.log_mul (pow_ne_zero _ base_pos.ne') initial_pos.ne', Real.log_pow] at logs
  rw [le_div_iff₀ (Real.log_pos base_gt_one)]
  rw [Real.log_div final_pos.ne' initial_pos.ne']
  linarith

theorem hops_le_log_ratio {initial final : ℝ} {hops : ℕ}
    (initial_pos : 0 < initial)
    (growth : φ ^ hops * initial ≤ final) :
    (hops : ℝ) ≤ Real.log (final / initial) / Real.log φ :=
  hops_le_log_ratio_base Real.one_lt_goldenRatio initial_pos growth

end Meeting
end BuyAtBulkTight.Spanner
