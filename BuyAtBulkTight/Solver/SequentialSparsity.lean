import BuyAtBulkTight.Solver.SequentialRoutingGrid
import BuyAtBulkTight.Solver.SequentialCompact

/-! Support cardinality through actual oracle calls, path reindexing,
best-candidate selection, and restoration of deleted paths. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
attribute [local instance] Classical.propDecidable

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

namespace ResourceSystem
variable (S : ResourceSystem R h P)

def ExcessOracle.Sparse (M bound : ℕ) (oracle : S.ExcessOracle M) : Prop :=
  ∀ i x grid bounds, ((oracle.solve i x grid bounds).flow.positiveSupport).card ≤ bound

theorem oracle_sparse_mpr {S T : ResourceSystem R h P} {M bound : ℕ}
    (same : S = T) (typeEquality : S.ExcessOracle M = T.ExcessOracle M)
    (oracle : T.ExcessOracle M) (sparse : ExcessOracle.Sparse T M bound oracle) :
    ExcessOracle.Sparse S M bound (typeEquality.mpr oracle) := by
  cases same
  exact sparse

theorem reindexFlow_support_card {Q : Fin h → Type} [∀ i, Fintype (Q i)]
    (e : ∀ i, Q i ≃ P i) (i : Fin h) (f : UnitFlow (P i)) :
    (reindexFlow e i f).positiveSupport.card = f.positiveSupport.card := by
  classical
  apply Finset.card_bij (fun q _ => e i q)
  · intro q member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2⟩
  · intro q _ q' _ equal
    exact (e i).injective equal
  · intro p member
    refine ⟨(e i).symm p, ?_, (e i).apply_symm_apply p⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change f.mass ((e i) ((e i).symm p)) ≠ 0
    simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp member).2

theorem reindexOracle_sparse {Q : Fin h → Type} [∀ i, Fintype (Q i)]
    [∀ i, Nonempty (Q i)] (e : ∀ i, Q i ≃ P i) (M bound : ℕ)
    (oracle : S.ExcessOracle M) (sparse : oracle.Sparse S M bound) :
    (S.reindexOracle e M oracle).Sparse (S.reindex e) M bound := by
  intro i x grid bounds
  change (reindexFlow e i (oracle.solve i x grid bounds).flow).positiveSupport.card ≤ bound
  rw [reindexFlow_support_card]
  exact sparse i x grid bounds

theorem solve_sparse (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator (Fintype.card R) h K)) (bound : ℕ)
    (sparse : oracle.Sparse S (denominator (Fintype.card R) h K) bound) (i : Fin h) :
    ((S.solve K hr hh hK oracle).flow i).positiveSupport.card ≤ bound := by
  rw [S.solve_eq_bestCandidate]
  exact sparse i _ _ _

theorem fromRestricted_support_card (B : ℝ)
    (f : (S.restrictedSystem B).FractionalRouting) (i : Fin h) :
    ((S.fromRestricted B f).flow i).positiveSupport.card =
      (f.flow i).positiveSupport.card := by
  classical
  symm
  apply Finset.card_bij (fun q _ => q.val)
  · intro q member
    simpa [UnitFlow.positiveSupport, fromRestricted, extendRestrictedFlow, q.property] using member
  · intro q _ q' _ equal
    exact Subtype.ext equal
  · intro p member
    have nonzero : (if hp : S.Admissible B i p then (f.flow i).mass ⟨p,hp⟩ else 0) ≠ 0 := by
      simpa [UnitFlow.positiveSupport, fromRestricted, extendRestrictedFlow] using member
    have admissible : S.Admissible B i p := by
      by_contra no
      simp only [dif_neg no, ne_eq, not_true_eq_false] at nonzero
    refine ⟨⟨p, admissible⟩, ?_, rfl⟩
    simpa only [UnitFlow.positiveSupport, Finset.mem_filter, Finset.mem_univ,
      true_and, dif_pos admissible] using nonzero

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
