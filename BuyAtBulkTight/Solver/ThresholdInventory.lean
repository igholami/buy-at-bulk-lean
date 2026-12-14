import BuyAtBulkTight.Solver.SuccessfulTest

set_option autoImplicit false

/-! Retained path inventories and an actual feasible seed for every connected test. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Threshold
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}
variable (lp : FinitePathLP G (Fin h) P) (threshold : ℝ)

def retainedPaths (i : Fin h) : Finset (P i) :=
  Deletion.keptPaths lp (Deletion.expensiveResources lp threshold) i

theorem mem_retainedPaths (i : Fin h) (p : P i) :
    p ∈ retainedPaths lp threshold i ↔ p ∈ lp.paths i ∧
      ∀ v ∈ (lp.path i p).val.support, lp.buying v ≤ threshold := by
  classical
  unfold retainedPaths Deletion.keptPaths avoidingPaths
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hdis⟩
    refine ⟨hp, ?_⟩
    intro v hv
    by_contra hn
    exact Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr hv)
      ((Deletion.mem_expensiveResources lp threshold v).mpr (lt_of_not_ge hn))
  · rintro ⟨hp, hcheap⟩
    refine ⟨hp, Finset.disjoint_left.mpr ?_⟩
    intro v hv he
    exact not_lt_of_ge (hcheap v (List.mem_toFinset.mp hv))
      ((Deletion.mem_expensiveResources lp threshold v).mp he)

def Connected : Prop := ∀ i, (retainedPaths lp threshold i).Nonempty

def seedIndex (connected : Connected lp threshold) (i : Fin h) : P i :=
  Classical.choose (connected i)

theorem seedIndex_mem (connected : Connected lp threshold) (i : Fin h) :
    seedIndex lp threshold connected i ∈ retainedPaths lp threshold i :=
  Classical.choose_spec (connected i)

def retainedPrice (v : V) : ℝ :=
  if v ∈ Deletion.expensiveResources lp threshold then 0 else lp.buying v

theorem retainedPrice_nonneg (v : V) : 0 ≤ retainedPrice lp threshold v := by
  unfold retainedPrice
  split_ifs
  · exact le_rfl
  · exact lp.buying_nonneg v

theorem retainedPrice_le (v : V) : retainedPrice lp threshold v ≤ lp.buying v := by
  unfold retainedPrice
  split_ifs
  · exact lp.buying_nonneg v
  · exact le_rfl

theorem retainedPrice_le_threshold (hthreshold : 0 ≤ threshold) (v : V) :
    retainedPrice lp threshold v ≤ threshold := by
  unfold retainedPrice
  split_ifs with hv
  · exact hthreshold
  · exact le_of_not_gt (fun h => hv ((Deletion.mem_expensiveResources lp threshold v).mpr h))

theorem retainedPrice_total (hthreshold : 0 ≤ threshold) :
    (∑ v, retainedPrice lp threshold v) ≤ (Fintype.card V : ℝ) * threshold := by
  calc
    _ ≤ ∑ _v : V, threshold := Finset.sum_le_sum fun v _ => retainedPrice_le_threshold lp threshold hthreshold v
    _ = _ := by simp

theorem retainedPrice_source (i : Fin h) : retainedPrice lp threshold (lp.source i) = 0 := by
  unfold retainedPrice
  split_ifs <;> simp [lp.source_buying]

theorem retainedPrice_target (i : Fin h) : retainedPrice lp threshold (lp.target i) = 0 := by
  unfold retainedPrice
  split_ifs <;> simp [lp.target_buying]

def seedFlow (connected : Connected lp threshold) (i : Fin h) (p : P i) : ℝ :=
  if p = seedIndex lp threshold connected i then 1 else 0

theorem seedFlow_nonneg (connected : Connected lp threshold) (i : Fin h) (p : P i) :
    0 ≤ seedFlow lp threshold connected i p := by
  unfold seedFlow
  split_ifs <;> norm_num

theorem seedFlow_unit (connected : Connected lp threshold) (i : Fin h) :
    ∑ p ∈ retainedPaths lp threshold i, seedFlow lp threshold connected i p = 1 := by
  classical
  simp [seedFlow, seedIndex_mem lp threshold connected i]

def seed (connected : Connected lp threshold) : FinitePathLP G (Fin h) P where
  source := lp.source
  target := lp.target
  paths := retainedPaths lp threshold
  path := lp.path
  flow := seedFlow lp threshold connected
  buying := retainedPrice lp threshold
  length := lp.length
  opening v := if v ∈ Deletion.expensiveResources lp threshold then 0 else 1
  buying_nonneg := retainedPrice_nonneg lp threshold
  length_nonneg := lp.length_nonneg
  opening_nonneg v := by split_ifs <;> norm_num
  opening_le_one v := by split_ifs <;> norm_num
  flow_nonneg := seedFlow_nonneg lp threshold connected
  unit := seedFlow_unit lp threshold connected
  capacity i v := by
    by_cases hv : v ∈ Deletion.expensiveResources lp threshold
    · simp only [ite_eq_left hv]
      have hzero : resourceLoad (retainedPaths lp threshold i) (seedFlow lp threshold connected i)
          (fun p => (lp.path i p).val.support.toFinset) v = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hnot : v ∉ (lp.path i p).val.support.toFinset := by
          intro hin
          exact not_lt_of_ge ((mem_retainedPaths lp threshold i p).mp hp |>.2 v
            (List.mem_toFinset.mp hin)) ((Deletion.mem_expensiveResources lp threshold v).mp hv)
        simp [hnot]
      exact le_of_eq hzero
    · simp only [ite_eq_right hv]
      calc
        _ ≤ ∑ p ∈ retainedPaths lp threshold i, seedFlow lp threshold connected i p := by
          apply Finset.sum_le_sum
          intro p _
          split_ifs
          · exact le_rfl
          · exact seedFlow_nonneg lp threshold connected i p
        _ = 1 := seedFlow_unit lp threshold connected i
  source_buying := retainedPrice_source lp threshold
  source_length := lp.source_length
  target_buying := retainedPrice_target lp threshold
  target_length := lp.target_length

end BuyAtBulkTight.Solver.Threshold
