import BuyAtBulkTight.Rounding.ConditionalObjective
import BuyAtBulkTight.Spanner.CoverAssembly

set_option autoImplicit false

/-! Direct rounding of the retained half of each actual path distribution.
This deals uniformly with zero buying budget and small request counts. -/

noncomputable section
namespace BuyAtBulkTight.Rounding
namespace FinitePathLP
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type} (lp : FinitePathLP G (Fin h) P)

theorem exists_half_path (i : Fin h) :
    ∃ q ∈ lp.paths i, 0 < lp.flow i q ∧ lp.pathBuying i q ≤ 2*lp.buyingBudget ∧
      lp.pathLength i q ≤ 2*lp.fractionalLength i := by
  obtain ⟨cutoff,q,hq,hr,_,hb,hl,_⟩ := lp.exists_retained (1/2) (by norm_num) (by norm_num) i
  have hr' : q ∈ lp.paths i ∧ 0 < lp.flow i q ∧ lp.pathLength i q ≤ cutoff :=
    Finset.mem_filter.mp hr
  refine ⟨q,hr'.1,hr'.2.1,?_,hr'.2.2.trans ?_⟩
  · convert hb using 1 <;> ring
  · convert hl using 1 <;> ring

def halfPathIndex (i : Fin h) : P i := Classical.choose (lp.exists_half_path i)

theorem halfPathIndex_spec (i : Fin h) :
    lp.halfPathIndex i ∈ lp.paths i ∧ 0 < lp.flow i (lp.halfPathIndex i) ∧
      lp.pathBuying i (lp.halfPathIndex i) ≤ 2*lp.buyingBudget ∧
      lp.pathLength i (lp.halfPathIndex i) ≤ 2*lp.fractionalLength i :=
  Classical.choose_spec (lp.exists_half_path i)

def directOutput : IntegralOutput lp where
  bought := Finset.univ.biUnion (fun i => (lp.path i (lp.halfPathIndex i)).val.support.toFinset)
  path i := lp.path i (lp.halfPathIndex i)
  supported i v hv := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hv⟩

theorem directOutput_buying : lp.directOutput.buying ≤ 2*h*lp.buyingBudget := by
  have hu := Spanner.sum_biUnion_le Finset.univ
    (fun i => (lp.path i (lp.halfPathIndex i)).val.support.toFinset) lp.buying lp.buying_nonneg
  change lp.directOutput.buying ≤ _ at hu
  have hs : (∑ i, ∑ v ∈ (lp.path i (lp.halfPathIndex i)).val.support.toFinset, lp.buying v) ≤
      ∑ _i : Fin h, 2*lp.buyingBudget := by
    apply Finset.sum_le_sum
    intro i _
    rw [← pathCost_eq_sum]
    exact (lp.halfPathIndex_spec i).2.2.1
  apply hu.trans
  convert hs using 1 <;> simp <;> ring

theorem directOutput_length (i : Fin h) :
    walkCost lp.length (lp.directOutput.path i).val ≤ 2*lp.fractionalLength i :=
  (lp.halfPathIndex_spec i).2.2.2

theorem directOutput_zero (i : Fin h) (hi : lp.fractionalLength i = 0) :
    walkCost lp.length (lp.directOutput.path i).val = 0 := by
  have hb := lp.directOutput_length i
  rw [hi,mul_zero] at hb
  exact le_antisymm hb (walkCost_nonneg lp.length lp.length_nonneg _)

theorem directOutput_rental (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    lp.directOutput.rental weight ≤ 2*fractionalRental lp weight := by
  have hs := Finset.sum_le_sum (fun (i : Fin h) (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (lp.directOutput_length i) (hw i))
  change lp.directOutput.rental weight ≤ _ at hs
  apply hs.trans_eq
  unfold fractionalRental
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem directOutput_zero_buying (hB : lp.buyingBudget = 0) : lp.directOutput.buying = 0 := by
  have hb := lp.directOutput_buying
  rw [hB,mul_zero] at hb
  exact le_antisymm hb (Finset.sum_nonneg (fun v _ => lp.buying_nonneg v))

/-- Every path is one of the supplied paths with strictly positive flow. -/
theorem directOutput_positive_path (i : Fin h) :
    ∃ q ∈ lp.paths i, 0 < lp.flow i q ∧ lp.directOutput.path i = lp.path i q :=
  ⟨lp.halfPathIndex i,(lp.halfPathIndex_spec i).1,(lp.halfPathIndex_spec i).2.1,rfl⟩

end FinitePathLP
end BuyAtBulkTight.Rounding
