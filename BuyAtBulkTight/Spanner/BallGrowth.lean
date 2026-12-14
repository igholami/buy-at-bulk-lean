import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Finite breadth-first balls and the first successful growth test

The balls here are defined by neighbor expansion in an actual finite graph.
Their stabilization proves termination; the logarithmic radius follows from
the failed tests before the first successful one, not from a radius assumption.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def expandBall (s : Finset V) : Finset V :=
  s ∪ s.biUnion (fun v => G.neighborFinset v)

def bfsBall (root : V) : ℕ → Finset V
  | 0 => {root}
  | n + 1 => expandBall G (bfsBall root n)

theorem subset_expandBall (s : Finset V) : s ⊆ expandBall G s :=
  Finset.subset_union_left

theorem expandBall_mono {s t : Finset V} (h : s ⊆ t) :
    expandBall G s ⊆ expandBall G t := by
  apply Finset.union_subset_union h
  intro v hv
  obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨w, h hw, hvw⟩

theorem bfsBall_subset_succ (root : V) (n : ℕ) :
    bfsBall G root n ⊆ bfsBall G root (n + 1) :=
  subset_expandBall G _

theorem root_mem_bfsBall (root : V) (n : ℕ) : root ∈ bfsBall G root n := by
  induction n with
  | zero => simp [bfsBall]
  | succ n ih => exact bfsBall_subset_succ G root n ih

theorem adj_mem_next_ball (root : V) (n : ℕ) {v w : V}
    (hv : v ∈ bfsBall G root n) (hvw : G.Adj v w) :
    w ∈ bfsBall G root (n + 1) := by
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact ⟨v, hv, (G.mem_neighborFinset v w).mpr hvw⟩

/-- A clique meeting an inner ball is entirely in its one-step expansion. -/
theorem clique_subset_outer_ball (root : V) (n : ℕ) (s : Finset V)
    (hclique : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → G.Adj v w)
    (hinter : (s ∩ bfsBall G root n).Nonempty) :
    s ⊆ bfsBall G root (n + 1) := by
  obtain ⟨v, hv⟩ := hinter
  obtain ⟨hvs, hvb⟩ := Finset.mem_inter.mp hv
  intro w hw
  by_cases h : v = w
  · exact h ▸ bfsBall_subset_succ G root n hvb
  · exact adj_mem_next_ball G root n hvb (hclique v hvs w hw h)

/-- An actual finite breadth-first search has a stationary ball before it
could add more vertices than the graph contains. -/
theorem exists_stationary_ball (root : V) :
    ∃ n < Fintype.card V, bfsBall G root (n + 1) = bfsBall G root n := by
  by_contra h
  have hstrict : ∀ n < Fintype.card V,
      (bfsBall G root n).card < (bfsBall G root (n + 1)).card := by
    intro n hn
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨bfsBall_subset_succ G root n, ?_⟩
    intro heq
    exact h ⟨n, hn, heq.symm⟩
  have hcard : ∀ n ≤ Fintype.card V, n + 1 ≤ (bfsBall G root n).card := by
    intro n
    induction n with
    | zero => intro _; simp [bfsBall]
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hs := hstrict n (by omega)
      omega
  have hl := hcard (Fintype.card V) le_rfl
  have hu := Finset.card_le_univ (bfsBall G root (Fintype.card V))
  omega

section Growth

/-- The arithmetic part of the first-growth-test argument. The stopping
index is the least successful test of the supplied mass sequence. -/
theorem first_growth_stop_bound (mass : ℕ → ℝ) (rootMass N gamma : ℝ)
    (hroot : 0 < rootMass) (hN : 0 < N) (hgamma : 1 < gamma)
    (hzero : mass 0 = rootMass)
    (hupper : ∀ n, mass n ≤ N * rootMass)
    (hex : ∃ n, mass (n + 1) ≤ gamma * mass n) :
    ∃ j : ℕ, mass (j + 1) ≤ gamma * mass j ∧
      (j : ℝ) ≤ Real.log N / Real.log gamma := by
  classical
  let j := Nat.find hex
  have hj : mass (j + 1) ≤ gamma * mass j := Nat.find_spec hex
  have hfailed : ∀ n < j, gamma * mass n < mass (n + 1) := by
    intro n hn
    exact lt_of_not_ge (Nat.find_min hex hn)
  have hg : 0 < gamma := lt_trans (by norm_num) hgamma
  have hgrowth : ∀ n ≤ j, gamma ^ n * rootMass ≤ mass n := by
    intro n
    induction n with
    | zero => intro _; simp [hzero]
    | succ n ih =>
      intro hn
      have hi := mul_le_mul_of_nonneg_left (ih (by omega)) hg.le
      have hf := hfailed n (by omega)
      rw [pow_succ]
      nlinarith
  have hp : gamma ^ j ≤ N := by
    have h1 := hgrowth j le_rfl
    have h2 := hupper j
    nlinarith
  have hlog := Real.log_le_log (pow_pos hg j) hp
  rw [Real.log_pow] at hlog
  refine ⟨j, hj, ?_⟩
  exact (le_div_iff₀ (Real.log_pos hgamma)).mpr hlog

/-- With the root chosen at maximum activity, the geometric test stops at
the asserted logarithmic radius in the actual breadth-first balls. -/
theorem exists_bfs_growth_stop (root : V) (a : V → ℝ) (gamma : ℝ)
    (ha : ∀ v, 0 ≤ a v) (hroot : 0 < a root)
    (hmax : ∀ v, a v ≤ a root) (hgamma : 1 < gamma) :
    ∃ j : ℕ,
      (∑ v ∈ bfsBall G root (j + 1), a v) ≤
        gamma * (∑ v ∈ bfsBall G root j, a v) ∧
      (j : ℝ) ≤ Real.log (Fintype.card V) / Real.log gamma := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  have hupper : ∀ n, (∑ v ∈ bfsBall G root n, a v) ≤
      (Fintype.card V : ℝ) * a root := by
    intro n
    calc
      (∑ v ∈ bfsBall G root n, a v) ≤ ∑ v, a v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => ha v)
      _ ≤ ∑ _v : V, a root := Finset.sum_le_sum (fun v _ => hmax v)
      _ = (Fintype.card V : ℝ) * a root := by simp
  have hex : ∃ n, (∑ v ∈ bfsBall G root (n + 1), a v) ≤
      gamma * (∑ v ∈ bfsBall G root n, a v) := by
    obtain ⟨n, _, hn⟩ := exists_stationary_ball G root
    refine ⟨n, ?_⟩
    rw [hn]
    have hs : 0 ≤ ∑ v ∈ bfsBall G root n, a v :=
      Finset.sum_nonneg (fun v _ => ha v)
    nlinarith
  exact first_growth_stop_bound (fun n => ∑ v ∈ bfsBall G root n, a v)
    (a root) (Fintype.card V) gamma hroot (by exact_mod_cast hcard)
    hgamma (by simp [bfsBall]) hupper hex

end Growth
end BuyAtBulkTight.Spanner
