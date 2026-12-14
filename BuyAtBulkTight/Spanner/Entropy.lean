import BuyAtBulkTight.Spanner.Coalescence
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# Weighted origin changes and entropy

The restart threshold is two. The local weighted charge is defined from the
actual largest-packet rule, and is bounded by the increase in `s log s`.
The merge-tree induction telescopes these increases, including free merges
at layer boundaries. Logarithms here are natural; division by `log 2` gives
the base-two bounds in the paper.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators

namespace Meeting
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def entropyGain (mass : ι → ℝ) : ℝ :=
  total mass * Real.log (total mass) - ∑ i, mass i * Real.log (mass i)

theorem entropyGain_nonneg (mass : ι → ℝ) (positive : ∀ i, 0 < mass i) :
    0 ≤ entropyGain mass := by
  have terms : ∀ i, mass i * Real.log (mass i) ≤ mass i * Real.log (total mass) := by
    intro i
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (positive i) (le_total mass (fun j => (positive j).le) i))
      (positive i).le
  have summed := Finset.sum_le_sum (s := Finset.univ) fun i _ => terms i
  rw [← Finset.sum_mul] at summed
  exact sub_nonneg.mpr summed

theorem weightedCharge_restart (mass : ι → ℝ)
    (restart : 2 * mass (winner mass) ≤ total mass) :
    weightedCharge 2 false mass = total mass := by
  have charges (i : ι) : branchCharge 2 false mass i = 1 := by
    simp [branchCharge, originCharge, restart]
  simp only [weightedCharge, charges, Nat.cast_one, mul_one]
  rfl

theorem weightedCharge_retained (mass : ι → ℝ)
    (retained : ¬2 * mass (winner mass) ≤ total mass) :
    weightedCharge 2 false mass = 2 * (total mass - mass (winner mass)) := by
  have term (i : ι) : mass i * (branchCharge 2 false mass i : ℝ) =
      2 * mass i - (if i = winner mass then 2 * mass i else 0) := by
    by_cases win : i = winner mass
    · simp [branchCharge, originCharge, retained, win]
    · simp [branchCharge, originCharge, retained, win]
      ring
  unfold weightedCharge
  simp_rw [term]
  rw [Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  dsimp [total]
  ring

/-- Grouping all losing packets can only decrease entropy gain. -/
theorem sum_mul_log_le_winner_group (mass : ι → ℝ) (positive : ∀ i, 0 < mass i)
    (_losing_pos : 0 < total mass - mass (winner mass)) :
    (∑ i, mass i * Real.log (mass i)) ≤
      mass (winner mass) * Real.log (mass (winner mass)) +
        (total mass - mass (winner mass)) * Real.log (total mass - mass (winner mass)) := by
  let L := total mass - mass (winner mass)
  let m := mass (winner mass)
  have terms (i : ι) : mass i * Real.log (mass i) ≤
      mass i * Real.log L +
        (if i = winner mass then m * Real.log m - m * Real.log L else 0) := by
    by_cases win : i = winner mass
    · simp only [win, if_true]
      dsimp [m]
      linarith
    · simp only [if_neg win, add_zero]
      have at_most : mass i ≤ L := by
        have pair := loser_add_winner_le_total mass (fun j => (positive j).le) i win
        dsimp [L]
        linarith
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (positive i) at_most) (positive i).le
  calc
    _ ≤ ∑ i, (mass i * Real.log L +
        (if i = winner mass then m * Real.log m - m * Real.log L else 0)) :=
      Finset.sum_le_sum fun i _ => terms i
    _ = total mass * Real.log L + (m * Real.log m - m * Real.log L) := by
      simp [Finset.sum_add_distrib, ← Finset.sum_mul, total]
    _ = _ := by dsimp [L, m]; ring

/-- The chord between zero and one-half in binary entropy. -/
theorem binary_entropy_chord {q : ℝ} (nonneg : 0 ≤ q) (half : q ≤ 1 / 2) :
    2 * q * Real.log 2 ≤ Real.binEntropy q := by
  have concave := Real.strictConcave_binEntropy.concaveOn
  have h := concave.2
    (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * q by linarith)
    (show 0 ≤ 2 * q by linarith)
    (show (1 - 2 * q) + 2 * q = 1 by ring)
  have midpoint : Real.binEntropy (1 / 2) = Real.log 2 := by
    simpa [one_div] using Real.binEntropy_two_inv
  have mixture : (2 * q) * (1 / 2) = q := by ring
  simpa only [smul_eq_mul, Real.binEntropy_zero, mul_zero, zero_add,
    midpoint, mixture] using h

theorem entropy_split_identity {M m L : ℝ} (m_pos : 0 < m) (L_pos : 0 < L)
    (sum : M = m + L) :
    M * Real.binEntropy (L / M) =
      M * Real.log M - m * Real.log m - L * Real.log L := by
  have M_pos : 0 < M := by rw [sum]; positivity
  have complement : 1 - L / M = m / M := by
    apply (eq_div_iff M_pos.ne').2
    field_simp [M_pos.ne']
    linarith
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  rw [complement, Real.log_div L_pos.ne' M_pos.ne', Real.log_div m_pos.ne' M_pos.ne']
  rw [sum]
  field_simp [(add_pos m_pos L_pos).ne']
  ring

/-- The actual weighted charge is paid by the meeting's entropy gain. -/
theorem weightedCharge_entropy (free : Bool) (mass : ι → ℝ) (positive : ∀ i, 0 < mass i) :
    weightedCharge 2 free mass * Real.log 2 ≤ entropyGain mass := by
  cases free
  · by_cases restart : 2 * mass (winner mass) ≤ total mass
    · have terms (i : ι) : mass i * Real.log (mass i) + mass i * Real.log 2 ≤
          mass i * Real.log (total mass) := by
        have twice : 2 * mass i ≤ total mass :=
          (mul_le_mul_of_nonneg_left (le_winner mass i) (by norm_num)).trans restart
        have logs := Real.log_le_log (mul_pos (by norm_num) (positive i)) twice
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (positive i).ne'] at logs
        have scaled := mul_le_mul_of_nonneg_left logs (positive i).le
        nlinarith
      have summed := Finset.sum_le_sum (s := Finset.univ) fun i _ => terms i
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at summed
      rw [weightedCharge_restart mass restart]
      unfold entropyGain
      change (∑ i, mass i * Real.log (mass i)) + total mass * Real.log 2 ≤
        total mass * Real.log (total mass) at summed
      linarith
    · let M := total mass
      let m := mass (winner mass)
      let L := M - m
      have M_pos : 0 < M := total_pos mass positive
      have m_pos : 0 < m := positive (winner mass)
      have L_nonneg : 0 ≤ L := sub_nonneg.mpr (le_total mass (fun i => (positive i).le) _)
      rw [weightedCharge_retained mass restart]
      by_cases zero : L = 0
      · change 2 * L * Real.log 2 ≤ entropyGain mass
        rw [zero]
        simpa using entropyGain_nonneg mass positive
      · have L_pos : 0 < L := lt_of_le_of_ne L_nonneg (Ne.symm zero)
        have half : L / M ≤ 1 / 2 := by
          apply (div_le_iff₀ M_pos).2
          have noRestart : M < 2 * m := lt_of_not_ge restart
          dsimp [L]
          linarith
        have chord := binary_entropy_chord (div_nonneg L_pos.le M_pos.le) half
        have grouped := sum_mul_log_le_winner_group mass positive L_pos
        have split := entropy_split_identity m_pos L_pos (by dsimp [L]; ring : M = m + L)
        change 2 * L * Real.log 2 ≤ entropyGain mass
        calc
          _ = M * (2 * (L / M) * Real.log 2) := by field_simp [M_pos.ne'] <;> ring
          _ ≤ M * Real.binEntropy (L / M) := mul_le_mul_of_nonneg_left chord M_pos.le
          _ = M * Real.log M - m * Real.log m - L * Real.log L := split
          _ ≤ entropyGain mass := by
            unfold entropyGain
            change (∑ i, mass i * Real.log (mass i)) ≤ m * Real.log m + L * Real.log L at grouped
            dsimp [M]
            linarith
  · simpa using entropyGain_nonneg mass positive

/-- Finite entropy is largest at equal masses. This follows by summing
`log (M / (n * mass i)) ≤ M / (n * mass i) - 1` over the actual packets. -/
theorem entropyGain_le_total_log_card (mass : ι → ℝ) (positive : ∀ i, 0 < mass i) :
    entropyGain mass ≤ total mass * Real.log (Fintype.card ι) := by
  let M := total mass
  let n : ℝ := Fintype.card ι
  have M_pos : 0 < M := total_pos mass positive
  have n_pos : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have terms (i : ι) :
      mass i * Real.log M - mass i * Real.log n - mass i * Real.log (mass i) ≤
        M / n - mass i := by
    have ratio_pos : 0 < M / (n * mass i) := div_pos M_pos (mul_pos n_pos (positive i))
    have logs := Real.log_le_sub_one_of_pos ratio_pos
    have scaled := mul_le_mul_of_nonneg_left logs (positive i).le
    rw [Real.log_div M_pos.ne' (mul_pos n_pos (positive i)).ne',
      Real.log_mul n_pos.ne' (positive i).ne'] at scaled
    have cancel : mass i * (M / (n * mass i) - 1) = M / n - mass i := by
      field_simp [n_pos.ne', (positive i).ne'] <;> ring
    rw [cancel] at scaled
    nlinarith
  have summed := Finset.sum_le_sum (s := Finset.univ) fun i _ => terms i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at summed
  change M * Real.log M - M * Real.log n -
      (∑ i, mass i * Real.log (mass i)) ≤ n * (M / n) - M at summed
  have cancel : n * (M / n) - M = 0 := by field_simp [n_pos.ne']; ring
  rw [cancel] at summed
  unfold entropyGain
  dsimp [M, n] at summed
  linarith

end Meeting

namespace MergeTree

/-- Entropy gains telescope through all layers and all free coalescences. -/
theorem weightedHops_entropy (T : MergeTree) (positive : T.Positive) :
    T.weightedHops 2 * Real.log 2 ≤
      T.mass * Real.log T.mass - T.leafPotential := by
  induction T with
  | leaf s => simp [weightedHops, mass, leafPotential]
  | merge n children free ih =>
      have childrenBound := Finset.sum_le_sum (s := Finset.univ)
        fun i _ => ih i (positive i)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at childrenBound
      have localBound := Meeting.weightedCharge_entropy free
        (fun i => (children i).mass) (fun i => mass_pos (children i) (positive i))
      simp only [weightedHops, mass, leafPotential]
      unfold Meeting.entropyGain Meeting.total at localBound
      nlinarith

theorem weightedHops_mul_log_two_le (T : MergeTree) (positive : T.Positive) :
    T.weightedHops 2 * Real.log 2 ≤ T.mass * Real.log (Fintype.card T.Leaf) := by
  classical
  have bound := Meeting.entropyGain_le_total_log_card
    (fun leaf : T.Leaf => T.initialMass leaf) (initialMass_pos T positive)
  unfold Meeting.entropyGain Meeting.total at bound
  rw [sum_initialMass, ← leafPotential_eq_sum] at bound
  exact (weightedHops_entropy T positive).trans bound

/-- The weighted base-two count over the entire genealogy. -/
theorem weightedHops_le_mass_log_card (T : MergeTree) (positive : T.Positive) :
    T.weightedHops 2 ≤ T.mass * (Real.log (Fintype.card T.Leaf) / Real.log 2) := by
  rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact weightedHops_mul_log_two_le T positive

/-- Discarding padding mass only reduces the weighted origin count. -/
theorem subweights_hop_bound (T : MergeTree) (positive : T.Positive)
    (weight : T.Leaf → ℝ) (bounded : ∀ leaf, weight leaf ≤ T.initialMass leaf) :
    (∑ leaf : T.Leaf, weight leaf * (T.originHops 2 leaf : ℝ)) ≤
      T.mass * (Real.log (Fintype.card T.Leaf) / Real.log 2) := by
  have termwise : (∑ leaf : T.Leaf, weight leaf * (T.originHops 2 leaf : ℝ)) ≤
      ∑ leaf : T.Leaf, T.initialMass leaf * (T.originHops 2 leaf : ℝ) :=
    Finset.sum_le_sum fun leaf _ =>
      mul_le_mul_of_nonneg_right (bounded leaf) (Nat.cast_nonneg _)
  rw [← weightedHops_eq_sum] at termwise
  exact termwise.trans (weightedHops_le_mass_log_card T positive)

end MergeTree
end BuyAtBulkTight.Spanner
