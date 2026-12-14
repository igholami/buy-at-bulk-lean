import BuyAtBulkTight.Spanner.MergeEvents
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Cumulative coalescing-mass accounting

A merge tree is the complete genealogy of a packet. Leaves are the distinct
initial packets. Every internal node combines a nonempty family of packets,
and its mass is their sum. No constructor splits a packet. A free merge
represents coalescence at a layer boundary or at the root: its mass is still
the full sum, although it incurs no origin-change charge.

The principal results bound origin changes over the entire tree, without a
factor for its number of layers. The graph construction must separately show
that its sweep produces this genealogy and realizes each charge by links.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators goldenRatio

/-- A finite genealogy of packets, including zero-charge boundary merges. -/
inductive MergeTree where
  | leaf (initialMass : ℝ)
  | merge (arity : ℕ) (children : Fin (arity + 1) → MergeTree) (free : Bool)

namespace MergeTree

noncomputable def mass : MergeTree → ℝ
  | .leaf s => s
  | .merge _ children _ => ∑ i, mass (children i)

/-- Only the initial masses need be required positive. -/
def Positive : MergeTree → Prop
  | .leaf s => 0 < s
  | .merge _ children _ => ∀ i, Positive (children i)

/-- A leaf identity is its unique sequence of child indices. -/
def Leaf : MergeTree → Type
  | .leaf _ => PUnit
  | .merge _ children _ => (i : _) × Leaf (children i)

noncomputable instance leafFintype (T : MergeTree) : Fintype T.Leaf := by
  induction T with
  | leaf s => exact inferInstanceAs (Fintype PUnit)
  | merge n children free ih =>
      letI : ∀ i : Fin (n + 1), Fintype (children i).Leaf := ih
      exact inferInstanceAs (Fintype ((i : Fin (n + 1)) × (children i).Leaf))

noncomputable instance leafNonempty (T : MergeTree) : Nonempty T.Leaf := by
  induction T with
  | leaf s => exact ⟨PUnit.unit⟩
  | merge n children free ih =>
      exact ⟨⟨0, Classical.choice (ih 0)⟩⟩

noncomputable def initialMass : (T : MergeTree) → T.Leaf → ℝ
  | .leaf s, _ => s
  | .merge _ children _, ⟨i, terminal⟩ => initialMass (children i) terminal

theorem mass_pos (T : MergeTree) (positive : T.Positive) : 0 < T.mass := by
  induction T with
  | leaf s => exact positive
  | merge n children free ih =>
      exact Meeting.total_pos (fun i => (children i).mass) (fun i => ih i (positive i))

theorem initialMass_pos (T : MergeTree) (positive : T.Positive) (leaf : T.Leaf) :
    0 < T.initialMass leaf := by
  induction T with
  | leaf s => exact positive
  | merge n children free ih =>
      rcases leaf with ⟨i, leaf⟩
      exact ih i (positive i) leaf

theorem positive_of_initialMass_pos (T : MergeTree)
    (positive : ∀ leaf : T.Leaf, 0 < T.initialMass leaf) : T.Positive := by
  induction T with
  | leaf s => exact positive PUnit.unit
  | merge n children free ih =>
      intro i
      exact ih i fun terminal => positive ⟨i, terminal⟩

theorem sum_initialMass (T : MergeTree) : (∑ leaf : T.Leaf, T.initialMass leaf) = T.mass := by
  induction T with
  | leaf s =>
      change (∑ _ : PUnit, s) = s
      simp
  | merge n children free ih =>
      change (∑ leaf : (i : Fin (n + 1)) × (children i).Leaf,
        (children leaf.1).initialMass leaf.2) = ∑ i, (children i).mass
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => ih i

/-- All charged changes along a leaf's entire genealogy. -/
noncomputable def originHops (threshold : ℝ) : (T : MergeTree) → T.Leaf → ℕ
  | .leaf _, _ => 0
  | .merge _ children free, ⟨i, terminal⟩ =>
      originHops threshold (children i) terminal +
        Meeting.branchCharge threshold free (fun j => (children j).mass) i

/-- Positive-charge meetings for the threshold-two rule. -/
noncomputable def binaryChanges : (T : MergeTree) → T.Leaf → ℕ
  | .leaf _, _ => 0
  | .merge _ children free, ⟨i, terminal⟩ =>
      binaryChanges (children i) terminal +
        Meeting.changeIndicator free (fun j => (children j).mass) i

/-- Number of layer-boundary/root coalescences along the genealogy. This
does not assert that those coalescences have zero graph distance. -/
def freeCount : (T : MergeTree) → T.Leaf → ℕ
  | .leaf _, _ => 0
  | .merge _ children free, ⟨i, terminal⟩ =>
      freeCount (children i) terminal + if free then 1 else 0

/-- Full mass, including mass acquired in earlier layers, pays for all
golden-ratio origin changes simultaneously. -/
theorem cumulative_golden_growth (T : MergeTree) (positive : T.Positive) (leaf : T.Leaf) :
    φ ^ T.originHops φ leaf * T.initialMass leaf ≤ T.mass := by
  induction T with
  | leaf s => simp [originHops, initialMass, mass]
  | merge n children free ih =>
      rcases leaf with ⟨i, leaf⟩
      have child := ih i (positive i) leaf
      have nonneg : ∀ j, 0 ≤ (children j).mass :=
        fun j => (mass_pos (children j) (positive j)).le
      have localGrowth := Meeting.branch_golden_growth free
        (fun j => (children j).mass) nonneg i
      simp only [originHops, initialMass, mass, pow_add]
      calc
        _ = φ ^ Meeting.branchCharge φ free (fun j => (children j).mass) i *
            (φ ^ (children i).originHops φ leaf * (children i).initialMass leaf) := by ring
        _ ≤ φ ^ Meeting.branchCharge φ free (fun j => (children j).mass) i *
            (children i).mass :=
          mul_le_mul_of_nonneg_left child (pow_nonneg Real.goldenRatio_pos.le _)
        _ ≤ _ := localGrowth

theorem originHops_le_log_ratio (T : MergeTree) (positive : T.Positive) (leaf : T.Leaf) :
    (T.originHops φ leaf : ℝ) ≤
      Real.log (T.mass / T.initialMass leaf) / Real.log φ :=
  Meeting.hops_le_log_ratio (initialMass_pos T positive leaf)
    (cumulative_golden_growth T positive leaf)

/-- Threshold-two charges still have logarithmic individual depth. -/
theorem cumulative_binary_growth (T : MergeTree) (positive : T.Positive) (leaf : T.Leaf) :
    (2 : ℝ) ^ T.binaryChanges leaf * T.initialMass leaf ≤ T.mass := by
  induction T with
  | leaf s => simp [binaryChanges, initialMass, mass]
  | merge n children free ih =>
      rcases leaf with ⟨i, leaf⟩
      have child := ih i (positive i) leaf
      have nonneg : ∀ j, 0 ≤ (children j).mass :=
        fun j => (mass_pos (children j) (positive j)).le
      have localGrowth := Meeting.branch_binary_growth free
        (fun j => (children j).mass) nonneg i
      simp only [binaryChanges, initialMass, mass, pow_add]
      calc
        _ = (2 : ℝ) ^ Meeting.changeIndicator free (fun j => (children j).mass) i *
            ((2 : ℝ) ^ (children i).binaryChanges leaf * (children i).initialMass leaf) := by ring
        _ ≤ (2 : ℝ) ^ Meeting.changeIndicator free (fun j => (children j).mass) i *
            (children i).mass :=
          mul_le_mul_of_nonneg_left child (by positivity)
        _ ≤ _ := localGrowth

theorem originHops_two_le_twice_changes (T : MergeTree) (leaf : T.Leaf) :
    T.originHops 2 leaf ≤ 2 * T.binaryChanges leaf := by
  induction T with
  | leaf s => simp [originHops, binaryChanges]
  | merge n children free ih =>
      rcases leaf with ⟨i, leaf⟩
      have child := ih i leaf
      have localBound := Meeting.branchCharge_le_twice_indicator free
        (fun j => (children j).mass) i
      simp only [originHops, binaryChanges, Nat.mul_add]
      exact Nat.add_le_add child localBound

theorem originHops_two_le_log_ratio (T : MergeTree) (positive : T.Positive) (leaf : T.Leaf) :
    (T.originHops 2 leaf : ℝ) ≤
      2 * (Real.log (T.mass / T.initialMass leaf) / Real.log 2) := by
  have changes := Meeting.hops_le_log_ratio_base (by norm_num : (1 : ℝ) < 2)
    (initialMass_pos T positive leaf) (cumulative_binary_growth T positive leaf)
  have hops : (T.originHops 2 leaf : ℝ) ≤ 2 * (T.binaryChanges leaf : ℝ) := by
    exact_mod_cast originHops_two_le_twice_changes T leaf
  linarith

/-- The unweighted paper bound, as a consequence for unit initial packets. -/
theorem unit_originHops_le_log_card (T : MergeTree)
    (unitMass : ∀ leaf : T.Leaf, T.initialMass leaf = 1) (leaf : T.Leaf)
    (positive : T.Positive) :
    (T.originHops φ leaf : ℝ) ≤ Real.log (Fintype.card T.Leaf) / Real.log φ := by
  have totalMass : T.mass = (Fintype.card T.Leaf : ℝ) := by
    rw [← sum_initialMass T]
    simp [unitMass]
  simpa [totalMass, unitMass leaf] using originHops_le_log_ratio T positive leaf

/-- Weighted origin work; each meeting charges the full child packet mass. -/
noncomputable def weightedHops (threshold : ℝ) : MergeTree → ℝ
  | .leaf _ => 0
  | .merge _ children free =>
      (∑ i, weightedHops threshold (children i)) +
        Meeting.weightedCharge threshold free (fun i => (children i).mass)

/-- Sum of `s log s` over the initial packet masses. -/
noncomputable def leafPotential : MergeTree → ℝ
  | .leaf s => s * Real.log s
  | .merge _ children _ => ∑ i, leafPotential (children i)

theorem leafPotential_eq_sum (T : MergeTree) :
    T.leafPotential = ∑ leaf : T.Leaf, T.initialMass leaf * Real.log (T.initialMass leaf) := by
  induction T with
  | leaf s =>
      change s * Real.log s = ∑ _ : PUnit, s * Real.log s
      simp
  | merge n children free ih =>
      change (∑ i, (children i).leafPotential) =
        ∑ leaf : (i : Fin (n + 1)) × (children i).Leaf,
          (children leaf.1).initialMass leaf.2 * Real.log ((children leaf.1).initialMass leaf.2)
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => ih i

theorem weightedHops_eq_sum (threshold : ℝ) (T : MergeTree) :
    T.weightedHops threshold =
      ∑ leaf : T.Leaf, T.initialMass leaf * (T.originHops threshold leaf : ℝ) := by
  induction T with
  | leaf s => simp [weightedHops, Leaf, initialMass, originHops]
  | merge n children free ih =>
      change (∑ i, (children i).weightedHops threshold) +
          Meeting.weightedCharge threshold free (fun i => (children i).mass) =
        ∑ leaf : (i : Fin (n + 1)) × (children i).Leaf,
          (children leaf.1).initialMass leaf.2 *
            ((children leaf.1).originHops threshold leaf.2 +
              Meeting.branchCharge threshold free (fun i => (children i).mass) leaf.1 : ℕ)
      rw [Fintype.sum_sigma]
      simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_initialMass]
      rw [Meeting.weightedCharge]
      congr 1
      exact Finset.sum_congr rfl fun i _ => ih i

end MergeTree
end BuyAtBulkTight.Spanner
