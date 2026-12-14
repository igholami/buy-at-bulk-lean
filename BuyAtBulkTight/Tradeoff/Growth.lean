import BuyAtBulkTight.Spanner.Coalescence

/-! Local mass growth in the multiple-survivor genealogy implies one
cumulative logarithmic bound over the whole construction. -/
noncomputable section
namespace BuyAtBulkTight.Tradeoff
open BuyAtBulkTight.Spanner
open scoped BigOperators

def charged (g : ℝ) (free : Bool) {n : ℕ} (children : Fin (n + 1) → MergeTree) (i : Fin (n + 1)) : ℕ :=
  if 0 < Meeting.branchCharge g free (fun j => (children j).mass) i then 1 else 0

def changes (g : ℝ) : (T : MergeTree) → T.Leaf → ℕ
  | .leaf _, _ => 0
  | .merge _ children free, ⟨i, leaf⟩ => changes g (children i) leaf + charged g free children i

def SafeGrowth (g : ℝ) : MergeTree → Prop
  | .leaf _ => True
  | .merge _ children free =>
      (∀ i, SafeGrowth g (children i)) ∧
        ∀ i, 0 < Meeting.branchCharge g free (fun j => (children j).mass) i →
          g * (children i).mass ≤ ∑ j, (children j).mass

theorem safeGrowth_leaf (g mass : ℝ) : SafeGrowth g (.leaf mass) := trivial

theorem safeGrowth_free (g : ℝ) {n : ℕ} (children : Fin (n + 1) → MergeTree)
    (hs : ∀ i, SafeGrowth g (children i)) : SafeGrowth g (.merge n children true) := by
  refine ⟨hs, ?_⟩
  intro i hi
  simp [Meeting.branchCharge] at hi

theorem branch_factor (g : ℝ) {n : ℕ} (children : Fin (n + 1) → MergeTree) (free : Bool)
    (hp : ∀ i, (children i).Positive)
    (hs : SafeGrowth g (.merge n children free)) (i : Fin (n + 1)) :
    g ^ charged g free children i * (children i).mass ≤ ∑ j, (children j).mass := by
  by_cases hi : 0 < Meeting.branchCharge g free (fun j => (children j).mass) i
  · simpa [charged, hi] using hs.2 i hi
  · simpa [charged, hi, Meeting.total] using Meeting.le_total (fun j => (children j).mass)
      (fun j => ((children j).mass_pos (hp j)).le) i

theorem cumulative_growth (g : ℝ) (hg : 0 ≤ g) (T : MergeTree)
    (hp : T.Positive) (hs : SafeGrowth g T) (leaf : T.Leaf) :
    g ^ changes g T leaf * T.initialMass leaf ≤ T.mass := by
  induction T with
  | leaf mass => simp [changes, MergeTree.initialMass, MergeTree.mass]
  | merge n children free ih =>
      rcases leaf with ⟨i, leaf⟩
      have hc := ih i (hp i) (hs.1 i) leaf
      have hm := mul_le_mul_of_nonneg_left hc (pow_nonneg hg (charged g free children i))
      have hb := branch_factor g children free hp hs i
      change g ^ (changes g (children i) leaf + charged g free children i) *
        (children i).initialMass leaf ≤ ∑ j, (children j).mass
      rw [pow_add]
      convert hm.trans hb using 1 <;> ring

theorem originHops_le_twice_changes (g : ℝ) (T : MergeTree) (leaf : T.Leaf) :
    T.originHops g leaf ≤ 2 * changes g T leaf := by
  induction T with
  | leaf mass => simp [MergeTree.originHops, changes]
  | merge n children free ih =>
      rcases leaf with ⟨i, leaf⟩
      have hc := ih i leaf
      have hb := Meeting.branchCharge_le_two g free (fun j => (children j).mass) i
      change _ + _ ≤ 2 * (_ + charged g free children i)
      by_cases hi : 0 < Meeting.branchCharge g free (fun j => (children j).mass) i
      · simp only [charged, if_pos hi]
        omega
      · have hz := Nat.eq_zero_of_not_pos hi
        simp only [charged, if_neg hi, hz, Nat.add_zero]
        exact hc

theorem changes_log_bound (g : ℝ) (hg : 1 < g) (T : MergeTree)
    (hp : T.Positive) (hs : SafeGrowth g T) (leaf : T.Leaf)
    (hinitial : T.initialMass leaf = 1) (N : ℝ) (hN : T.mass ≤ N) :
    (changes g T leaf : ℝ) ≤ Real.log N / Real.log g := by
  have hpow := cumulative_growth g (by linarith) T hp hs leaf
  rw [hinitial, mul_one] at hpow
  have hl := Real.log_le_log (pow_pos (by linarith : 0 < g) _) (hpow.trans hN)
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos hg)).mpr hl

end BuyAtBulkTight.Tradeoff
