import BuyAtBulkTight.Solver.SequentialUnconditional
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option autoImplicit false

/-! Exact finite support and fixed-denominator encoding. These are size and
arithmetic facts about the constructed flows, not running-time claims. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

namespace UnitFlow
variable {A : Type} [Fintype A] (f : UnitFlow A)
local instance compactFlowDecEq : DecidableEq A := Classical.decEq _

def positiveSupport : Finset A := Finset.univ.filter fun p => f.mass p ≠ 0
def gridNumerator (M : ℕ) (p : A) : ℕ := ⌈(M : ℝ)*f.mass p⌉₊

theorem mass_le_one (p : A) : f.mass p ≤ 1 := by
  rw [← f.unit]
  exact Finset.single_le_sum (fun q _ => f.nonneg q) (Finset.mem_univ p)

theorem gridNumerator_cast {M : ℕ} (hM : 0 < M) (grid : ∀ p, OnGrid M (f.mass p)) (p : A) :
    (f.gridNumerator M p : ℝ) = (M : ℝ)*f.mass p := by
  obtain ⟨k,equal⟩ := grid p
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  simp [gridNumerator,equal,mul_div_cancel₀ _ hm]

theorem gridNumerator_value {M : ℕ} (hM : 0 < M) (grid : ∀ p, OnGrid M (f.mass p)) (p : A) :
    f.mass p = (f.gridNumerator M p : ℝ)/(M : ℝ) := by
  rw [f.gridNumerator_cast hM grid p]
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  field_simp

theorem gridNumerator_le {M : ℕ} (hM : 0 < M) (grid : ∀ p, OnGrid M (f.mass p)) (p : A) :
    f.gridNumerator M p ≤ M := by
  have hreal : (f.gridNumerator M p : ℝ) ≤ (M : ℝ) := by
    rw [f.gridNumerator_cast hM grid p]
    nlinarith [f.mass_le_one p,(show (0 : ℝ) < M by exact_mod_cast hM)]
  exact_mod_cast hreal

theorem gridNumerator_zero_iff {M : ℕ} (hM : 0 < M) (grid : ∀ p, OnGrid M (f.mass p)) (p : A) :
    f.gridNumerator M p = 0 ↔ f.mass p = 0 := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  have eq := f.gridNumerator_cast hM grid p
  constructor
  · intro zero
    rw [zero,Nat.cast_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left hm
  · intro zero
    rw [zero,mul_zero] at eq
    exact_mod_cast eq

theorem gridNumerator_total {M : ℕ} (hM : 0 < M) (grid : ∀ p, OnGrid M (f.mass p)) :
    ∑ p ∈ f.positiveSupport, f.gridNumerator M p = M := by
  have all : ∑ p, f.gridNumerator M p = M := by
    have real_eq : (∑ p, (f.gridNumerator M p : ℝ)) = M := by
      simp_rw [f.gridNumerator_cast hM grid]
      rw [← Finset.mul_sum,f.unit,mul_one]
    exact_mod_cast real_eq
  calc
    _ = ∑ p, f.gridNumerator M p := Finset.sum_subset
      (show f.positiveSupport ⊆ Finset.univ from Finset.subset_univ _) (by
        intro p _ missing
        have zero : f.mass p = 0 := by simpa [positiveSupport] using missing
        exact (f.gridNumerator_zero_iff hM grid p).mpr zero)
    _ = M := all

/-- An actual finite list of natural numerators and original paths. -/
def compactList (M : ℕ) : List (ℕ × A) :=
  f.positiveSupport.toList.map fun p => (f.gridNumerator M p,p)

theorem compactList_length (M : ℕ) :
    (f.compactList M).length = f.positiveSupport.card := by
  simp [compactList]

theorem compactList_mem (M : ℕ) (n : ℕ) (p : A) :
    (n,p) ∈ f.compactList M ↔ f.mass p ≠ 0 ∧ n = f.gridNumerator M p := by
  simp [compactList,positiveSupport,eq_comm]

theorem compactList_total {M : ℕ} (hM : 0 < M) (grid : ∀ p, OnGrid M (f.mass p)) :
    ((f.compactList M).map Prod.fst).sum = M := by
  simpa only [compactList,List.map_map,Function.comp_def,Finset.sum_map_toList]
    using f.gridNumerator_total hM grid

theorem compactList_entry {M : ℕ} (hM : 0 < M) (grid : ∀ p, OnGrid M (f.mass p))
    (entry : ℕ × A) (member : entry ∈ f.compactList M) :
    0 < entry.1 ∧ entry.1 ≤ M ∧ f.mass entry.2 = (entry.1 : ℝ)/(M : ℝ) := by
  obtain ⟨present,equal⟩ := (f.compactList_mem M entry.1 entry.2).mp member
  rw [equal]
  refine ⟨Nat.pos_of_ne_zero ?_,f.gridNumerator_le hM grid entry.2,
    f.gridNumerator_value hM grid entry.2⟩
  intro zero
  exact present ((f.gridNumerator_zero_iff hM grid entry.2).mp zero)

end UnitFlow

variable {V : Type} [Fintype V] (G : SimpleGraph V)
local instance compactGraphDecEq : DecidableEq V := Classical.decEq _
local instance compactGraphDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

theorem splitVertex_card : Fintype.card (SplitVertex V) = 2*Fintype.card V := by
  simp [SplitVertex,Nat.mul_comm]

theorem splitArc_card : Fintype.card (SplitArc G) = 2*Fintype.card V+2*G.edgeFinset.card := by
  simp [SplitArc,G.dart_card_eq_twice_card_edges,Nat.mul_comm]

theorem sparse_paths_le_twice_edges {s t : V} (f : UnitFlow (G.Path s t))
    (sparse : (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart+1) :
    f.positiveSupport.card ≤ 2*G.edgeFinset.card+1 := by
  simpa only [UnitFlow.positiveSupport,G.dart_card_eq_twice_card_edges] using sparse

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.UnitFlow.gridNumerator_total
#print axioms BuyAtBulkTight.Solver.Sequential.splitArc_card
