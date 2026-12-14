import BuyAtBulkTight.Tariff.RealLayers

/-! Exact real layer allocations, with original request identities retained. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

variable (D : GraphData) {A : Fin D.resourceCount → Type}
  [∀ a, Fintype (A a)] [∀ a, Nonempty (A a)]
  (f : RealFractionalSolution D.toInstance) (hf : RealFeasible D.toInstance f)
  (M : ∀ a, RationalMenu (A a))

def realRank (a : Fin D.resourceCount) : Equiv.Perm (Fin D.requestCount) :=
  (descendingOrder (fun i => realThroughput D f i a)).symm

def realPick (a : Fin D.resourceCount) (j : Fin D.requestCount) : A a :=
  Classical.choose ((M a).toReal.value_attained (ne_of_gt ((realResourceLayers D f hf a).load_pos j.isLt)))

def realLocalAllocation (a : Fin D.resourceCount) : LocalMenuSolution (realResourceLayers D f hf a) (A a) :=
  (realResourceLayers D f hf a).menuAllocation (realPick D f hf M a)

theorem realLocal_cost (a : Fin D.resourceCount) :
    (realLocalAllocation D f hf M a).cost (M a).toReal.buying (M a).toReal.rental =
      (realResourceLayers D f hf a).payment (M a).toReal.value := by
  apply (realResourceLayers D f hf a).menuAllocation_cost
  intro j
  exact Classical.choose_spec ((M a).toReal.value_attained (ne_of_gt ((realResourceLayers D f hf a).load_pos j.isLt)))

theorem realLocal_throughput (a : Fin D.resourceCount) (i : Fin D.requestCount) :
    (∑ option, (realLocalAllocation D f hf M a).usage (realRank D f a i) option) = realThroughput D f i a := by
  rw [(realLocalAllocation D f hf M a).throughput]
  exact sortedLayers.throughput_rank _ _ _ _ _ i

theorem realLocal_demand (a : Fin D.resourceCount) (i : Fin D.requestCount) :
    (realResourceLayers D f hf a).demand (realRank D f a i).val = demand D i :=
  sortedLayers.demand_rank _ _ _ _ _ i

theorem realLocal_rental (a : Fin D.resourceCount) (option : A a) :
    (∑ i, demand D i * (realLocalAllocation D f hf M a).usage (realRank D f a i) option) =
      ∑ j : Fin D.requestCount, (realResourceLayers D f hf a).demand j.val *
        (realLocalAllocation D f hf M a).usage j option := by
  simp_rw [← realLocal_demand D f hf a]
  exact Equiv.sum_comp (realRank D f a) (fun j => (realResourceLayers D f hf a).demand j.val *
    (realLocalAllocation D f hf M a).usage j option)

end BuyAtBulkTight.Tariff.GraphLayers
