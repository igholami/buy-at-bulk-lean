import BuyAtBulkTight.Solver.SequentialSplitProjection

set_option autoImplicit false

/-!
# A designated semantic decoder for a compact integer arc flow

The decoder is the existing finite bottleneck extraction with a fixed vertex
numbering.  Its actual option result, rather than a chosen path-distribution
witness, determines the list and all path masses below.  The compact
one-request computation does not execute this decoder: it is used to prove
that the retained integer arc flow represents simple unit paths.  In
particular, this file asserts no near-linear extraction-time bound.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution

open BuyAtBulk.CompactFlow BuyAtBulk.Computation.FlowDecomposition
open scoped BigOperators

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance decoderDecEq : DecidableEq V := Classical.decEq _
local instance decoderDecRel : DecidableRel G.Adj := Classical.decRel _

def extractionMatrix (M : ℕ) (g : SplitArc G → ℤ) : FlowMatrix (Fintype.card V) :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    projectedTransport G M g ((Fintype.equivFin V).symm u) ((Fintype.equivFin V).symm v)

@[simp] theorem extractionMatrix_decoded (M : ℕ) (g : SplitArc G → ℤ) :
    decodedFlow (Fintype.equivFin V) (extractionMatrix G M g) = projectedTransport G M g := by
  funext u v
  simp [decodedFlow, matrixFlow, extractionMatrix]

def extractionFuel (M : ℕ) (g : SplitArc G → ℤ) : ℕ :=
  (positiveArcs (projectedTransport G M g)).card + 1

def extractionRun (M : ℕ) (g : SplitArc G → ℤ) (s t : V) :
    Option (WeightedPaths G s t) :=
  extract G (Fintype.equivFin V) s t (extractionFuel G M g) (extractionMatrix G M g) 1

def extractionEntries (M : ℕ) (g : SplitArc G → ℤ) (s t : V) : WeightedPaths G s t :=
  (extractionRun G M g s t).getD []

theorem extractionEntries_spec {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (buying rental : V → ℤ) (g : SplitArc G → ℤ)
    (feasible : (splitNetwork G M x buying rental s t).Feasible (fun a => (g a : ℝ))) :
    extractionRun G M g s t = some (extractionEntries G M g s t) ∧
    (∀ entry ∈ extractionEntries G M g s t, 0 < entry.1) ∧
    ((extractionEntries G M g s t).map Prod.fst).sum = 1 ∧
    (∀ u v, ((extractionEntries G M g s t).map
      fun entry => entry.1 * transportVisits entry.2.val u v).sum ≤ projectedTransport G M g u v) ∧
    (extractionEntries G M g s t).length ≤ extractionFuel G M g ∧
    ∀ entry ∈ extractionEntries G M g s t, HasDenominator M entry.1 := by
  have nonnegative := projectedTransport_nonneg G x buying rental g feasible
  have nonedge : ∀ u v, ¬G.Adj u v → projectedTransport G M g u v = 0 :=
    fun u v absent => extendDart_nonedge G _ u v absent
  have balance : ∀ v,
      (∑ u, projectedTransport G M g v u) - (∑ u, projectedTransport G M g u v) =
        1 * ((if s = v then 1 else 0) - (if t = v then 1 else 0)) := by
    intro v
    linarith [projected_incoming G hM x buying rental g feasible v,
      projected_outgoing G hM x buying rental g feasible v]
  obtain ⟨entries, returned, positive, mass, arcs, length⟩ :=
    extract_correct G (Fintype.equivFin V) s t (extractionFuel G M g)
      (extractionMatrix G M g) 1
      (by simp [extractionFuel]) (by norm_num)
      (by simpa only [extractionMatrix_decoded] using nonnegative)
      (by simpa only [extractionMatrix_decoded] using nonedge)
      (by simpa only [extractionMatrix_decoded] using balance)
  have actual : extractionRun G M g s t = some entries := returned
  have selected : extractionEntries G M g s t = entries := by
    simp only [extractionEntries, actual, Option.getD_some]
  have denominator : ∀ u v, HasDenominator M (projectedTransport G M g u v) := by
    intro u v
    simp only [projectedTransport, extendDart]
    split_ifs
    · have den := Rat.den_dvd (g (.inr ⟨(u, v), by assumption⟩)) (M : ℤ)
      simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.natCast_dvd_natCast] using den
    · simp [HasDenominator]
  have entries_den := extract_denominator G (Fintype.equivFin V) s t
    (extractionFuel G M g) (extractionMatrix G M g) 1 M entries
    (by simp [HasDenominator])
    (by simpa only [extractionMatrix_decoded] using denominator) returned
  rw [selected]
  exact ⟨actual, positive, mass, by simpa only [extractionMatrix_decoded] using arcs,
    length, entries_den⟩

/-- The semantic unit path distribution is the actual decoder's list
aggregation.  No path distribution is selected by classical choice. -/
def decodedPaths {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (buying rental : V → ℤ) (g : SplitArc G → ℤ)
    (feasible : (splitNetwork G M x buying rental s t).Feasible (fun a => (g a : ℝ))) :
    UnitFlow (G.Path s t) := by
  let entries := extractionEntries G M g s t
  have spec := extractionEntries_spec G hM x buying rental g feasible
  have nonneg := pathListWeight_nonneg G entries spec.2.1
  have unit : (∑ p, pathListWeight G entries p) = 1 := by
    have equality := pathListWeight_sum G entries (fun _ => 1)
    calc
      _ = (entries.map Prod.fst).sum := by simpa only [mul_one] using equality
      _ = 1 := spec.2.2.1
  exact {
    mass := fun p => (pathListWeight G entries p : ℝ)
    nonneg := fun p => by exact_mod_cast nonneg p
    unit := by exact_mod_cast unit }

@[simp] theorem decodedPaths_mass {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (buying rental : V → ℤ) (g : SplitArc G → ℤ)
    (feasible : (splitNetwork G M x buying rental s t).Feasible (fun a => (g a : ℝ)))
    (p : G.Path s t) :
    (decodedPaths G hM x buying rental g feasible).mass p =
      (pathListWeight G (extractionEntries G M g s t) p : ℝ) := rfl

theorem decodedPaths_spec {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (buying rental : V → ℤ) (g : SplitArc G → ℤ)
    (feasible : (splitNetwork G M x buying rental s t).Feasible (fun a => (g a : ℝ))) :
    let f := decodedPaths G hM x buying rental g feasible
    (∀ p, OnGrid M (f.mass p)) ∧
    (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart + 1 ∧
    (∀ u v, f.transport G u v ≤ (projectedTransport G M g u v : ℝ)) ∧
    ∀ v, f.nodeLoad G v ≤ (projectedNode G M g v : ℝ) := by
  let entries := extractionEntries G M g s t
  let f := decodedPaths G hM x buying rental g feasible
  have spec := extractionEntries_spec G hM x buying rental g feasible
  have nonneg := pathListWeight_nonneg G entries spec.2.1
  have ongrid : ∀ p, OnGrid M (f.mass p) := by
    intro p
    have den := pathListWeight_denominator G entries M spec.2.2.2.2.2 p
    have value := scaledNumerator_value (pathListWeight G entries p) M hM den (nonneg p)
    refine ⟨scaledNumerator M (pathListWeight G entries p), ?_⟩
    change (pathListWeight G entries p : ℝ) =
      (scaledNumerator M (pathListWeight G entries p) : ℝ) / (M : ℝ)
    have casted := congrArg (fun q : ℚ => (q : ℝ)) value.symm
    simpa only [Rat.cast_div, Rat.cast_natCast] using casted
  have sparse : (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart + 1 := by
    have same : (Finset.univ.filter fun p => f.mass p ≠ 0) =
        (Finset.univ.filter fun p => pathListWeight G entries p ≠ 0) := by
      ext p
      simp [f, entries]
    rw [same]
    exact (pathListWeight_sparse G entries).trans (spec.2.2.2.2.1.trans
      (Nat.add_le_add_right (positiveArcs_card_le_darts G (projectedTransport G M g)
        (fun u v absent => extendDart_nonedge G _ u v absent)) 1))
  have arcBound : ∀ u v, f.transport G u v ≤ (projectedTransport G M g u v : ℝ) := by
    intro u v
    have aggregation := pathListWeight_sum G entries (fun p => transportVisits p.val u v)
    have arcs := spec.2.2.2.1 u v
    rw [← aggregation] at arcs
    change (∑ p, (pathListWeight G entries p : ℝ) * (transportVisits p.val u v : ℝ)) ≤ _
    exact_mod_cast arcs
  refine ⟨ongrid, sparse, arcBound, ?_⟩
  intro v
  rw [f.incoming G v]
  have sumBound := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => arcBound u v
  have incoming : (projectedNode G M g v : ℝ) =
      (∑ u, (projectedTransport G M g u v : ℝ)) + if s = v then 1 else 0 := by
    have equality := congrArg (fun q : ℚ => (q : ℝ))
      (projected_incoming G hM x buying rental g feasible v)
    by_cases equal : s = v
    all_goals simpa only [equal, ite_true, ite_false, Rat.cast_add, Rat.cast_sum,
      Rat.cast_one, Rat.cast_zero] using equality
  rw [incoming]
  exact add_le_add sumBound le_rfl

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution

#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.decodedPaths_spec
