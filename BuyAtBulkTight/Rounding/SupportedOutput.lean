import BuyAtBulkTight.Rounding.PositiveSupport

/-! Lifting from the positive-flow input graph and removing unused
purchases preserves every bound and enforces source support. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type}

namespace IntegralOutput
variable {lp : FinitePathLP G (Fin h) P}

def SourceSupported (out : IntegralOutput lp) : Prop :=
  (∀ v ∈ out.bought, v ∈ lp.positiveVertices) ∧
    ∀ i e, e ∈ (out.path i).val.edges → e ∈ lp.positiveEdges

def liftPositive (out : IntegralOutput lp.restrictPositive) : IntegralOutput lp where
  bought := Finset.univ.biUnion (fun i => (out.path i).val.support.toFinset)
  path i := ⟨(out.path i).val.mapLe lp.positiveGraph_le, (out.path i).property.mapLe _⟩
  supported i := by
    intro v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr ?_⟩
    change v ∈ ((out.path i).val.mapLe lp.positiveGraph_le).support at hv
    erw [Walk.support_mapLe_eq_support] at hv
    exact hv

theorem liftPositive_buying (out : IntegralOutput lp.restrictPositive) :
    (liftPositive (lp := lp) out).buying ≤ out.buying := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact out.supported i v (List.mem_toFinset.mp hv)
  · intro v _ _
    exact lp.buying_nonneg v

@[simp] theorem liftPositive_length (out : IntegralOutput lp.restrictPositive) (i : Fin h) :
    walkCost lp.length ((liftPositive (lp := lp) out).path i).val =
      walkCost lp.restrictPositive.length (out.path i).val := by
  exact congrArg (Packing.listCost lp.length)
    (Walk.support_mapLe_eq_support lp.positiveGraph_le (out.path i).val)

@[simp] theorem liftPositive_rental (out : IntegralOutput lp.restrictPositive) (weight : Fin h → ℝ) :
    (liftPositive (lp := lp) out).rental weight = out.rental weight := by
  unfold rental
  apply Finset.sum_congr rfl
  intro i _
  rw [liftPositive_length (lp := lp) out i]

theorem liftPositive_objective (out : IntegralOutput lp.restrictPositive) (weight : Fin h → ℝ) :
    (liftPositive (lp := lp) out).objective weight ≤ out.objective weight := by
  unfold objective
  rw [liftPositive_rental (lp := lp) out weight]
  exact add_le_add (liftPositive_buying (lp := lp) out) le_rfl

theorem liftPositive_sourceSupported (out : IntegralOutput lp.restrictPositive) :
    (liftPositive (lp := lp) out).SourceSupported := by
  constructor
  · intro v hv
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact lp.positiveGraph_walk_vertices i (out.path i).val v (List.mem_toFinset.mp hv)
  · intro i e he
    change e ∈ ((out.path i).val.mapLe lp.positiveGraph_le).edges at he
    rw [Walk.edges_mapLe_eq_edges] at he
    exact (lp.positiveGraph_edges e).mp ((out.path i).val.edges_subset_edgeSet he)

end IntegralOutput

@[simp] theorem restrictPositive_fractionalRental (lp : FinitePathLP G (Fin h) P)
    (weight : Fin h → ℝ) : fractionalRental lp.restrictPositive weight = fractionalRental lp weight := by
  unfold fractionalRental
  simp only [lp.restrictPositive_fractionalLength]

end BuyAtBulkTight.Rounding
