import BuyAtBulkTight.Solver.SequentialPathFlows
import BuyAtBulkTight.Solver.SequentialGrid
import BuyAtBulk.Computation.FlowDecomposition.Denominators

set_option autoImplicit false

/-! Sparse extraction at the given denominator. The executable bottleneck
algorithm preserves this denominator and removes a positive arc at each
nonfinal extraction. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open BuyAtBulk.CompactFlow BuyAtBulk.Computation.FlowDecomposition
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance gridDecompDecEq : DecidableEq V := Classical.decEq _
local instance gridDecompDecRel : DecidableRel G.Adj := Classical.decRel _

def pathListWeight (entries : WeightedPaths G s t) (p : G.Path s t) : ℚ :=
  (entries.map fun entry => if entry.2 = p then entry.1 else 0).sum

theorem pathListWeight_sum (entries : WeightedPaths G s t) (weight : G.Path s t → ℚ) :
    (∑ p, pathListWeight G entries p * weight p) =
      (entries.map fun entry => entry.1 * weight entry.2).sum := by
  classical
  induction entries with
  | nil => simp [pathListWeight]
  | cons entry rest ih =>
    simp only [pathListWeight, List.map_cons, List.sum_cons] at *
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, ih]
    congr 1
    simp

theorem pathListWeight_nonneg (entries : WeightedPaths G s t)
    (positive : ∀ entry ∈ entries, 0 < entry.1) (p : G.Path s t) :
    0 ≤ pathListWeight G entries p := by
  apply List.sum_nonneg
  intro q member
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
  split_ifs
  · exact (positive entry present).le
  · rfl

theorem pathListWeight_denominator (entries : WeightedPaths G s t) (M : ℕ)
    (den : ∀ entry ∈ entries, HasDenominator M entry.1) (p : G.Path s t) :
    HasDenominator M (pathListWeight G entries p) := by
  induction entries with
  | nil => simp [pathListWeight, HasDenominator]
  | cons entry rest ih =>
    simp only [pathListWeight, List.map_cons, List.sum_cons]
    apply (Rat.add_den_dvd_lcm _ _).trans
    apply Nat.lcm_dvd
    · split_ifs
      · exact den entry (by simp)
      · simp [HasDenominator]
    · exact ih (fun e he => den e (by simp [he]))

theorem pathListWeight_zero (entries : WeightedPaths G s t) (p : G.Path s t)
    (absent : p ∉ entries.map Prod.snd) : pathListWeight G entries p = 0 := by
  induction entries with
  | nil => simp [pathListWeight]
  | cons entry rest ih =>
    have hhead : entry.2 ≠ p := by
      intro eq
      apply absent
      simp [eq]
    have hrest : p ∉ rest.map Prod.snd := by
      intro mem
      exact absent (by simp [mem])
    simp only [pathListWeight, List.map_cons, List.sum_cons, hhead, ite_false, zero_add]
    exact ih hrest

theorem pathListWeight_sparse (entries : WeightedPaths G s t) :
    (Finset.univ.filter fun p => pathListWeight G entries p ≠ 0).card ≤ entries.length := by
  classical
  have subset :
      (Finset.univ.filter fun p => pathListWeight G entries p ≠ 0) ⊆
        (entries.map Prod.snd).toFinset := by
    intro p hp
    by_contra absent
    have hz := pathListWeight_zero G entries p (by simpa using absent)
    exact (Finset.mem_filter.mp hp).2 hz
  exact (Finset.card_le_card subset).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map _))

theorem positiveArcs_card_le_darts (transport : V → V → ℚ)
    (nonedge : ∀ u v, ¬G.Adj u v → transport u v = 0) :
    (positiveArcs transport).card ≤ Fintype.card G.Dart := by
  classical
  let embed : {e // e ∈ positiveArcs transport} → G.Dart := fun e =>
    ⟨e.val, by
      by_contra missing
      have hp := (Finset.mem_filter.mp e.property).2
      rw [nonedge _ _ missing] at hp
      exact (lt_irrefl 0) hp⟩
  have injective : Function.Injective embed := by
    intro a b equal
    apply Subtype.ext
    exact congrArg SimpleGraph.Dart.toProd equal
  simpa using Fintype.card_le_of_injective embed injective

/-- The actual extracted distribution has masses in the original `1/M` grid
and at most one more positive path than there are directed graph arcs. -/
theorem grid_unitPathFlow_of_transport (M : ℕ) (hM : 0 < M)
    (transport : V → V → ℚ) (node : V → ℚ)
    (nonnegative : ∀ u v, 0 ≤ transport u v)
    (nonedge : ∀ u v, ¬G.Adj u v → transport u v = 0)
    (den : ∀ u v, HasDenominator M (transport u v))
    (hin : ∀ v, node v = (∑ u, transport u v) + if s=v then 1 else 0)
    (hout : ∀ v, node v = (∑ u, transport v u) + if t=v then 1 else 0) :
    ∃ f : UnitFlow (G.Path s t), (∀ p, OnGrid M (f.mass p)) ∧
      (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart + 1 ∧
      (∀ u v, f.transport G u v ≤ (transport u v : ℝ)) ∧
      (∀ v, f.nodeLoad G v ≤ (node v : ℝ)) := by
  classical
  let numbering := Fintype.equivFin V
  let matrix : FlowMatrix (Fintype.card V) := Vector.ofFn fun u =>
    Vector.ofFn fun v => transport (numbering.symm u) (numbering.symm v)
  have decoded : decodedFlow numbering matrix = transport := by
    funext u v
    simp [decodedFlow, matrixFlow, matrix]
  have balance : ∀ v, (∑ u, transport v u)-(∑ u, transport u v) =
      1*((if s=v then 1 else 0)-(if t=v then 1 else 0)) := by
    intro v
    linarith [hin v, hout v]
  let fuel := (positiveArcs transport).card+1
  obtain ⟨entries,returned,positive,mass,arcs,length⟩ :=
    extract_correct G numbering s t fuel matrix 1 (by simpa [decoded,fuel])
      (by norm_num) (by simpa [decoded] using nonnegative)
      (by simpa [decoded] using nonedge) (by simpa [decoded] using balance)
  have denominator := extract_denominator G numbering s t fuel matrix 1 M entries
    (by simp [HasDenominator]) (by simpa [decoded] using den) returned
  let w := pathListWeight G entries
  have wnonneg : ∀ p, 0 ≤ w p := pathListWeight_nonneg G entries positive
  have wunit : ∑ p, w p = 1 := by
    have eq := pathListWeight_sum G entries (fun _ => 1)
    simpa [w, mass] using eq
  let f : UnitFlow (G.Path s t) := {
    mass := fun p => (w p : ℝ)
    nonneg := fun p => by exact_mod_cast wnonneg p
    unit := by exact_mod_cast wunit }
  have ongrid : ∀ p, OnGrid M (f.mass p) := by
    intro p
    have hden := pathListWeight_denominator G entries M denominator p
    have value := scaledNumerator_value (w p) M hM hden (wnonneg p)
    refine ⟨scaledNumerator M (w p), ?_⟩
    change (w p : ℝ) = (scaledNumerator M (w p) : ℝ)/(M : ℝ)
    have casted := congrArg (fun q : ℚ => (q : ℝ)) value.symm
    simpa only [Rat.cast_div,Rat.cast_natCast] using casted
  have sparse : (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart+1 := by
    have same : (Finset.univ.filter fun p => f.mass p ≠ 0) =
        (Finset.univ.filter fun p => pathListWeight G entries p ≠ 0) := by
      ext p
      simp [f,w]
    rw [same]
    exact (pathListWeight_sparse G entries).trans (length.trans (Nat.add_le_add_right
      (positiveArcs_card_le_darts G transport nonedge) 1))
  have arcBound : ∀ u v, f.transport G u v ≤ (transport u v : ℝ) := by
    intro u v
    have hw := pathListWeight_sum G entries (fun p => transportVisits p.val u v)
    have ha := arcs u v
    rw [decoded, ← hw] at ha
    change (∑ p, (w p : ℝ)*(transportVisits p.val u v : ℝ)) ≤ _
    exact_mod_cast ha
  refine ⟨f,ongrid,sparse,arcBound,?_⟩
  intro v
  rw [f.incoming G v]
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => arcBound u v
  have hinc : (node v : ℝ) = (∑ u, (transport u v : ℝ)) + if s=v then 1 else 0 := by
    have hi := congrArg (fun q : ℚ => (q : ℝ)) (hin v)
    by_cases hv : s=v
    all_goals simpa only [hv,ite_true,ite_false,Rat.cast_add,Rat.cast_sum,
      Rat.cast_one,Rat.cast_zero] using hi
  rw [hinc]
  exact add_le_add hsum le_rfl

end BuyAtBulkTight.Solver.Sequential
