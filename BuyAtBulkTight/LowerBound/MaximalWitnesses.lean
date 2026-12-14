import BuyAtBulkTight.LowerBound.DyadicIntervals
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Disjoint maximal witnesses

Every selected dyadic interval is contained in an inclusion-maximal selected
interval. Distinct maximal intervals have disjoint edge sets, so the estimate
inside one maximal interval adds without multiplicity.
-/

namespace BuyAtBulkTight.LowerBound.DyadicInterval

open scoped BigOperators

theorem scale_le_of_subset {I J : DyadicInterval} (h : I.edges ⊆ J.edges) :
    I.scale ≤ J.scale := by
  have hc := Finset.card_le_card h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2 ^ I.scale ≤ 2 ^ J.scale by simpa [width] using hc)

theorem eq_of_scale_eq_of_common_point {I J : DyadicInterval}
    (h : I.scale = J.scale) {x : ℕ} (hx : x ∈ I.edges) (hy : x ∈ J.edges) : I = J := by
  have hi : I.index = J.index := by
    by_contra hne
    have hd : Disjoint (aligned I.width I.index) (aligned I.width J.index) :=
      aligned_disjoint hne
    exact (Finset.disjoint_left.mp hd) hx (by simpa [edges, width, h] using hy)
  cases I
  cases J
  simp_all

/-- Maximality expressed by the scale order. -/
def maximal (S : Finset DyadicInterval) : Finset DyadicInterval :=
  S.filter fun I => ∀ J ∈ S, I.edges ⊆ J.edges → J.scale ≤ I.scale

@[simp] theorem mem_maximal {S : Finset DyadicInterval} {I : DyadicInterval} :
    I ∈ maximal S ↔ I ∈ S ∧ ∀ J ∈ S, I.edges ⊆ J.edges → J.scale ≤ I.scale := by
  simp [maximal]

theorem maximal_subset (S : Finset DyadicInterval) : maximal S ⊆ S :=
  Finset.filter_subset _ _

theorem exists_maximal_above {S : Finset DyadicInterval} {I : DyadicInterval}
    (hI : I ∈ S) : ∃ J ∈ maximal S, I.edges ⊆ J.edges := by
  let A := S.filter fun J => I.edges ⊆ J.edges
  have hA : A.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨hI, Finset.Subset.refl _⟩⟩
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image A DyadicInterval.scale hA
  obtain ⟨hJS, hIJ⟩ := Finset.mem_filter.mp hJ
  refine ⟨J, mem_maximal.mpr ⟨hJS, ?_⟩, hIJ⟩
  intro K hKS hJK
  exact hmax K (Finset.mem_filter.mpr ⟨hKS, hIJ.trans hJK⟩)

theorem maximal_pairwise_disjoint (S : Finset DyadicInterval) :
    (maximal S : Set DyadicInterval).PairwiseDisjoint DyadicInterval.edges := by
  intro I hI J hJ hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hIS, hImax⟩ := mem_maximal.mp hI
  obtain ⟨hJS, hJmax⟩ := mem_maximal.mp hJ
  have hscale : I.scale = J.scale := by
    rcases nested_of_common_point hx hy with h | h
    · exact le_antisymm (scale_le_of_subset h) (hImax J hJS h)
    · exact le_antisymm (hJmax I hIS h) (scale_le_of_subset h)
  exact hne (eq_of_scale_eq_of_common_point hscale hx hy)

theorem maximal_biUnion (S : Finset DyadicInterval) :
    (maximal S).biUnion DyadicInterval.edges = S.biUnion DyadicInterval.edges := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨I, maximal_subset S hI, hxI⟩
  · intro x hx
    obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨J, hJ, hIJ⟩ := exists_maximal_above hI
    exact Finset.mem_biUnion.mpr ⟨J, hJ, hIJ hxI⟩

theorem sum_maximal_width (S : Finset DyadicInterval) :
    (∑ I ∈ maximal S, I.width) = (S.biUnion DyadicInterval.edges).card := by
  rw [← maximal_biUnion S, Finset.card_biUnion (maximal_pairwise_disjoint S)]
  simp

/-- A local charging estimate adds over maximal witnesses. Multiplication by
`d` keeps the paper's rational coefficient in exact natural arithmetic. -/
theorem sum_le_of_local_charge (S : Finset DyadicInterval) (d C : ℕ)
    (hlocal : ∀ J ∈ maximal S,
      d * (∑ I ∈ S.filter (fun I => I.edges ⊆ J.edges), I.width) ≤ C * J.width) :
    d * (∑ I ∈ S, I.width) ≤ C * (S.biUnion DyadicInterval.edges).card := by
  have hcover : (∑ I ∈ S, I.width) ≤
      ∑ I ∈ S, ∑ J ∈ maximal S, if I.edges ⊆ J.edges then I.width else 0 := by
    apply Finset.sum_le_sum
    intro I hI
    obtain ⟨J, hJ, hIJ⟩ := exists_maximal_above hI
    calc
      I.width = if I.edges ⊆ J.edges then I.width else 0 := by simp [hIJ]
      _ ≤ ∑ K ∈ maximal S, if I.edges ⊆ K.edges then I.width else 0 :=
        Finset.single_le_sum (f := fun K : DyadicInterval =>
          if I.edges ⊆ K.edges then I.width else 0) (fun _ _ => Nat.zero_le _) hJ
  have hcover' : (∑ I ∈ S, I.width) ≤
      ∑ J ∈ maximal S, ∑ I ∈ S.filter (fun I => I.edges ⊆ J.edges), I.width := by
    rw [Finset.sum_comm] at hcover
    simpa only [Finset.sum_filter] using hcover
  calc
    d * (∑ I ∈ S, I.width) ≤
        d * (∑ J ∈ maximal S, ∑ I ∈ S.filter (fun I => I.edges ⊆ J.edges), I.width) :=
      Nat.mul_le_mul_left d hcover'
    _ = ∑ J ∈ maximal S,
        d * (∑ I ∈ S.filter (fun I => I.edges ⊆ J.edges), I.width) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ J ∈ maximal S, C * J.width :=
      Finset.sum_le_sum fun J hJ => hlocal J hJ
    _ = C * (S.biUnion DyadicInterval.edges).card := by
      rw [← Finset.mul_sum, sum_maximal_width]

end BuyAtBulkTight.LowerBound.DyadicInterval
