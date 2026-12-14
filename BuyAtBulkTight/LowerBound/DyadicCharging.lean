import BuyAtBulkTight.LowerBound.MaximalWitnesses

/-!
# Sparse dyadic witness charging

A source block has `2 * 2^u` half-cells. There is at most one request per
block, so a family of route witnesses has at most one selected interval in
each source block at each scale. The proof below charges all selected widths
to their union with the exact factor used in the manuscript.
-/

namespace BuyAtBulkTight.LowerBound.DyadicInterval

open scoped BigOperators

/-- The source block containing a half-cell; there are `2 * 2^u`
half-cells in a block. -/
def block (u : ℕ) (I : DyadicInterval) : DyadicInterval where
  scale := I.scale + (u + 1)
  index := I.index / 2 ^ (u + 1)

@[simp] theorem block_scale (u : ℕ) (I : DyadicInterval) :
    (block u I).scale = I.scale + (u + 1) := rfl

theorem block_width (u : ℕ) (I : DyadicInterval) :
    (block u I).width = (2 * 2 ^ u) * I.width := by
  simp only [width, block, pow_add, pow_succ]
  ring

theorem subset_block (u : ℕ) (I : DyadicInterval) :
    I.edges ⊆ (block u I).edges := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := mem_aligned.mp hx
  have hc : 0 < 2 ^ (u + 1) := by positivity
  have hd := Nat.div_mul_le_self I.index (2 ^ (u + 1))
  have hm := Nat.mod_lt I.index hc
  have he := Nat.mod_add_div I.index (2 ^ (u + 1))
  have hu : I.index + 1 ≤ (I.index / 2 ^ (u + 1) + 1) * 2 ^ (u + 1) := by
    nlinarith
  have hdl := Nat.mul_le_mul_right I.width hd
  have hdu := Nat.mul_le_mul_right I.width hu
  apply mem_aligned.mpr
  dsimp only [edges, block, width] at *
  rw [pow_add 2 I.scale (u + 1)]
  constructor <;> nlinarith

/-- One selected half-cell per source block at each scale. Blocks at different
scales have different scales themselves, so injectivity expresses both cases. -/
def BlockSeparated (u : ℕ) (S : Finset DyadicInterval) : Prop :=
  Set.InjOn (block u) (S : Set DyadicInterval)

theorem BlockSeparated.mono {u : ℕ} {S A : Finset DyadicInterval}
    (h : BlockSeparated u S) (hAS : A ⊆ S) : BlockSeparated u A := by
  intro I hI J hJ heq
  exact h (hAS hI) (hAS hJ) heq

/-- The contribution of one scale to one containing interval. -/
theorem scale_charge_le (u e : ℕ) (S : Finset DyadicInterval) (J : DyadicInterval)
    (hsep : BlockSeparated u S) (hscale : ∀ I ∈ S, I.scale = e)
    (hsub : ∀ I ∈ S, I.edges ⊆ J.edges) :
    (2 * 2 ^ u) * (∑ I ∈ S, I.width) ≤ (2 * 2 ^ u) * 2 ^ e + J.width := by
  by_cases hsmall : e + (u + 1) ≤ J.scale
  · have hblocks : ∀ I ∈ S, (block u I).edges ⊆ J.edges := by
      intro I hI
      obtain ⟨x, hx⟩ := I.edges_nonempty
      exact subset_of_common_point_of_scale_le (by simpa [hscale I hI] using hsmall)
        (subset_block u I hx) (hsub I hI hx)
    have hdis : (S : Set DyadicInterval).PairwiseDisjoint (fun I => (block u I).edges) := by
      intro I hI K hK hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hsc : (block u I).scale = (block u K).scale := by
        simp [hscale I hI, hscale K hK]
      exact hne (hsep hI hK (eq_of_scale_eq_of_common_point hsc hx hy))
    have hcard : (S.biUnion (fun I => (block u I).edges)).card ≤ J.width := by
      rw [← J.card_edges]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.mp hx
      exact hblocks I hI hxI
    rw [Finset.card_biUnion hdis] at hcard
    simp only [card_edges, block_width, ← Finset.mul_sum] at hcard
    omega
  · have hlarge : J.scale ≤ e + (u + 1) := by omega
    have hblocks : ∀ I ∈ S, J.edges ⊆ (block u I).edges := by
      intro I hI
      obtain ⟨x, hx⟩ := I.edges_nonempty
      exact subset_of_common_point_of_scale_le (by simpa [hscale I hI] using hlarge)
        (hsub I hI hx) (subset_block u I hx)
    have hcard : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro I hI K hK
      obtain ⟨x, hx⟩ := J.edges_nonempty
      have hsc : (block u I).scale = (block u K).scale := by
        simp [hscale I hI, hscale K hK]
      exact hsep hI hK (eq_of_scale_eq_of_common_point hsc (hblocks I hI hx) (hblocks K hK hx))
    have hsum : (∑ I ∈ S, I.width) = S.card * 2 ^ e := by
      calc
        _ = ∑ I ∈ S, 2 ^ e := by
          apply Finset.sum_congr rfl
          intro I hI
          simp [width, hscale I hI]
        _ = _ := by simp
    rw [hsum]
    have hmul := Nat.mul_le_mul_right (2 ^ e) hcard
    have hmul' := Nat.mul_le_mul_left (2 * 2 ^ u) hmul
    nlinarith

/-- Partition a finite sum by the scales occurring in it. -/
theorem sum_by_scale (S : Finset DyadicInterval) (m : ℕ)
    (hscale : ∀ I ∈ S, I.scale < m) :
    (∑ I ∈ S, I.width) =
      ∑ e ∈ Finset.range m, ∑ I ∈ S.filter (fun I => I.scale = e), I.width := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  have hi : I.scale ∈ Finset.range m := Finset.mem_range.mpr (hscale I hI)
  simp [hi]

/-- Exact local estimate: a maximal interval of `L` edges receives at most
`(4p+m)L/(2p)` total witness weight, where `p=2^u`. -/
theorem local_charge (u m : ℕ) (S : Finset DyadicInterval) (J : DyadicInterval)
    (hsep : BlockSeparated u S) (hJ : J.scale < m) :
    (2 * 2 ^ u) * (∑ I ∈ S.filter (fun I => I.edges ⊆ J.edges), I.width) ≤
      (4 * 2 ^ u + m) * J.width := by
  let A := S.filter fun I => I.edges ⊆ J.edges
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hAJ : ∀ I ∈ A, I.edges ⊆ J.edges := fun I hI => (Finset.mem_filter.mp hI).2
  have hsc : ∀ I ∈ A, I.scale < J.scale + 1 := by
    intro I hI
    exact Nat.lt_succ_of_le (scale_le_of_subset (hAJ I hI))
  have hsum := sum_by_scale A (J.scale + 1) hsc
  have hbound : ∀ e ∈ Finset.range (J.scale + 1),
      (2 * 2 ^ u) * (∑ I ∈ A.filter (fun I => I.scale = e), I.width) ≤
        (2 * 2 ^ u) * 2 ^ e + J.width := by
    intro e he
    apply scale_charge_le
    · exact hsep.mono ((Finset.filter_subset _ _).trans hAS)
    · intro I hI
      exact (Finset.mem_filter.mp hI).2
    · intro I hI
      exact hAJ I (Finset.mem_filter.mp hI).1
  change (2 * 2 ^ u) * (∑ I ∈ A, I.width) ≤ _
  rw [hsum, Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ Finset.range (J.scale + 1), ((2 * 2 ^ u) * 2 ^ e + J.width) :=
      Finset.sum_le_sum hbound
    _ = (2 * 2 ^ u) * (∑ e ∈ Finset.range (J.scale + 1), 2 ^ e) +
        (J.scale + 1) * J.width := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (4 * 2 ^ u + m) * J.width := by
      have hgeom := sum_widths_lt_twice J.scale
      have hprod := Nat.mul_le_mul_left (2 * 2 ^ u) (Nat.le_of_lt hgeom)
      have hlev := Nat.mul_le_mul_right J.width (show J.scale + 1 ≤ m by omega)
      dsimp [width] at *
      nlinarith

/-- The dyadic charging inequality used by the edge-only lower bound. This
is a theorem about arbitrary finite separated witness families. -/
theorem sparse_dyadic_charge (u m : ℕ) (S : Finset DyadicInterval)
    (hsep : BlockSeparated u S) (hscale : ∀ I ∈ S, I.scale < m) :
    (2 * 2 ^ u) * (∑ I ∈ S, I.width) ≤
      (4 * 2 ^ u + m) * (S.biUnion DyadicInterval.edges).card := by
  apply sum_le_of_local_charge
  intro J hJ
  exact local_charge u m S J hsep (hscale J (maximal_subset S hJ))

end BuyAtBulkTight.LowerBound.DyadicInterval
