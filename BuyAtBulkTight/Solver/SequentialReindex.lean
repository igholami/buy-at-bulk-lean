import BuyAtBulkTight.Solver.SequentialModel

set_option autoImplicit false
/-! Exact change of path indexing, including the actual excess oracle. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P Q : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
  [∀ i, Nonempty (P i)] [∀ i, Nonempty (Q i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P) (e : ∀ i, Q i ≃ P i)

def reindex : ResourceSystem R h Q where
  uses := fun i q => S.uses i (e i q)
  buying := S.buying
  rental := S.rental
  buying_nonneg := S.buying_nonneg
  rental_nonneg := S.rental_nonneg

def reindexFlow (i : Fin h) (f : UnitFlow (P i)) : UnitFlow (Q i) where
  mass := fun q => f.mass (e i q)
  nonneg := fun q => f.nonneg (e i q)
  unit := ((e i).sum_comp f.mass).trans f.unit

theorem reindex_load (i : Fin h) (f : UnitFlow (P i)) (v : R) :
    (S.reindex e).load i (reindexFlow e i f) v = S.load i f v := by
  exact (e i).sum_comp (fun p => if v ∈ S.uses i p then f.mass p else 0)

theorem reindex_pathCost (i : Fin h) (price : R → ℝ) (q : Q i) :
    (S.reindex e).pathCost i price q = S.pathCost i price (e i q) := rfl

theorem reindex_distance (i : Fin h) (price : R → ℝ) :
    (S.reindex e).distance i price = S.distance i price := by
  classical
  apply le_antisymm
  · change (S.reindex e).distance i price ≤ Finset.univ.inf' Finset.univ_nonempty _
    apply Finset.le_inf'
    intro p _
    have hd := (S.reindex e).distance_le_path i price ((e i).symm p)
    simpa only [reindex_pathCost,Equiv.apply_symm_apply] using hd
  · change S.distance i price ≤ Finset.univ.inf' Finset.univ_nonempty _
    apply Finset.le_inf'
    intro q _
    exact S.distance_le_path i price (e i q)

theorem reindex_excessCost (i : Fin h) (x : R → ℝ) (f : UnitFlow (P i)) :
    (S.reindex e).excessCost i x (reindexFlow e i f) = S.excessCost i x f := by
  unfold excessCost
  simp only [reindex_load]
  rfl

def reindexRouting (f : S.FractionalRouting) : (S.reindex e).FractionalRouting where
  flow := fun i => reindexFlow e i (f.flow i)
  opening := f.opening
  opening_nonneg := f.opening_nonneg
  opening_le_one := f.opening_le_one
  capacity := fun i v => by rw [S.reindex_load]; exact f.capacity i v

theorem reindexRouting_cost (f : S.FractionalRouting) :
    (S.reindexRouting e f).cost = f.cost := by
  unfold FractionalRouting.cost FractionalRouting.buyingCost FractionalRouting.rentalCost
  change (∑ v, S.buying v*f.opening v)+
    (∑ i, ∑ v, S.rental i v*(S.reindex e).load i (reindexFlow e i (f.flow i)) v) = _
  simp only [reindex_load]

def reindexResponse (i : Fin h) (x : R → ℝ) (out : S.ExcessResponse i x) :
    (S.reindex e).ExcessResponse i x where
  flow := reindexFlow e i out.flow
  price := out.price
  price_nonneg := out.price_nonneg
  price_le := out.price_le
  saturated_zero := out.saturated_zero
  primal_dual := by
    rw [S.reindex_excessCost,S.reindex_distance]
    exact out.primal_dual

def reindexOracle (M : ℕ) (oracle : S.ExcessOracle M) : (S.reindex e).ExcessOracle M where
  solve := fun i x grid bounds => S.reindexResponse e i x (oracle.solve i x grid bounds)

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.reindexRouting_cost
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.reindexOracle
