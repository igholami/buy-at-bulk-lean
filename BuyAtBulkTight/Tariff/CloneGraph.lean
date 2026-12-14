import Mathlib.Combinatorics.SimpleGraph.Paths
import BuyAtBulkTight.Tariff.Costs

/-!
# Explicit vertex copies, graph paths, and projection

Copies of adjacent original vertices are connected by all possible edges.
Projection maps an actual clone path to an original walk and erases its
cycles.  Every retained resource has a witnessed copy on the original
clone path, which permits demand assignment without counting a commodity
twice at a resource.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type*} (G : SimpleGraph V) (J : V → Type*)

def cloneGraph : SimpleGraph (Sigma J) where
  Adj a b := G.Adj a.1 b.1
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun a => G.loopless.irrefl a.1⟩

def forgetCopies : cloneGraph G J →g G where
  toFun := Sigma.fst
  map_rel' := fun h => h

def chooseCopies (σ : ∀ v, J v) : G →g cloneGraph G J where
  toFun v := ⟨v, σ v⟩
  map_rel' := fun h => h

theorem chooseCopies_injective (σ : ∀ v, J v) :
    Function.Injective (chooseCopies G J σ) := by
  intro a b h
  exact congrArg Sigma.fst h

def liftPath (σ : ∀ v, J v) {s t : V} (p : G.Path s t) :
    (cloneGraph G J).Path ⟨s, σ s⟩ ⟨t, σ t⟩ :=
  p.map (chooseCopies G J σ) (chooseCopies_injective G J σ)

theorem liftPath_mem {σ : ∀ v, J v} {s t v : V} {j : J v} (p : G.Path s t) :
    Sigma.mk v j ∈ (liftPath G J σ p).val.support ↔
      v ∈ p.val.support ∧ σ v = j := by
  change Sigma.mk v j ∈ (p.val.map (chooseCopies G J σ)).support ↔ _
  rw [SimpleGraph.Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨w, hw, he⟩
    have wv : w = v := congrArg Sigma.fst he
    subst w
    change Sigma.mk v (σ v) = Sigma.mk v j at he
    exact ⟨hw, eq_of_heq (Sigma.mk.inj he).2⟩
  · rintro ⟨hv, hj⟩
    refine ⟨v, hv, ?_⟩
    change Sigma.mk v (σ v) = Sigma.mk v j
    rw [hj]

variable [DecidableEq V]

def projectPath {a b : Sigma J} (p : (cloneGraph G J).Path a b) : G.Path a.1 b.1 :=
  (p.val.map (forgetCopies G J)).toPath

theorem projectPath_mem {a b : Sigma J} (p : (cloneGraph G J).Path a b) {v : V}
    (hv : v ∈ (projectPath G J p).val.support) :
    ∃ j : J v, Sigma.mk v j ∈ p.val.support := by
  have hm := (p.val.map (forgetCopies G J)).support_toPath_subset_support hv
  rw [SimpleGraph.Walk.support_map] at hm
  obtain ⟨⟨w, j⟩, hp, he⟩ := List.mem_map.mp hm
  change w = v at he
  subst w
  exact ⟨j, hp⟩

section Routing

variable {I : Type*} [Fintype I] [∀ v, Fintype (J v)]
  (source target : I → Sigma J) (paths : ∀ i, (cloneGraph G J).Path (source i) (target i))
  (demand : I → ℝ) (anchor : ∀ v, J v)

def retained (i : I) (v : V) : Prop := v ∈ (projectPath G J (paths i)).val.support

def assignedCopy (i : I) (v : V) : J v :=
  if hv : retained G J source target paths i v then
    Classical.choose (projectPath_mem G J (paths i) hv)
  else anchor v

theorem assignedCopy_used {i : I} {v : V}
    (hv : retained G J source target paths i v) :
    Sigma.mk v (assignedCopy G J source target paths anchor i v) ∈ (paths i).val.support := by
  simp only [assignedCopy, dif_pos hv]
  exact Classical.choose_spec (projectPath_mem G J (paths i) hv)

def rawLoad (v : V) (j : J v) : ℝ :=
  ∑ i, if Sigma.mk v j ∈ (paths i).val.support then demand i else 0

def assignedLoad (v : V) (j : J v) : ℝ :=
  ∑ i, if retained G J source target paths i v ∧
    assignedCopy G J source target paths anchor i v = j then demand i else 0

def projectedLoad (v : V) : ℝ :=
  ∑ i, if retained G J source target paths i v then demand i else 0

variable (hd : ∀ i, 0 ≤ demand i)

include hd in
theorem assignedLoad_nonneg (v : V) (j : J v) :
    0 ≤ assignedLoad G J source target paths demand anchor v j := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> first | exact hd i | exact le_rfl

include hd in
theorem rawLoad_nonneg (v : V) (j : J v) : 0 ≤ rawLoad G J source target paths demand v j := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> first | exact hd i | exact le_rfl

include hd in
theorem assignedLoad_le_rawLoad (v : V) (j : J v) :
    assignedLoad G J source target paths demand anchor v j ≤ rawLoad G J source target paths demand v j := by
  classical
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h h'
  · exact le_rfl
  · have used := assignedCopy_used G J source target paths anchor h.1
    rw [h.2] at used
    exact False.elim (h' used)
  · exact hd i
  · exact le_rfl

include hd in
theorem rawLoad_le_total (v : V) (j : J v) :
    rawLoad G J source target paths demand v j ≤ ∑ i, demand i := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | exact hd i

include hd in
theorem projectedLoad_le_total (v : V) :
    projectedLoad G J source target paths demand v ≤ ∑ i, demand i := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | exact hd i

theorem sum_assignedLoad (v : V) :
    (∑ j, assignedLoad G J source target paths demand anchor v j) =
      projectedLoad G J source target paths demand v := by
  classical
  unfold assignedLoad projectedLoad
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : retained G J source target paths i v
  · simp [h, eq_comm]
  · simp [h]

include anchor hd in
/-- The assigned loads sum to the projected load, which is at most total
demand.  Raw clone loads need not have a bounded sum and are never used
as the arguments of a subadditivity step. -/
theorem projection_cost_le (v : V) {C : ℝ → ℝ}
    (h0 : C 0 = 0) (mono : MonotoneOn C (Set.Icc 0 (∑ i, demand i)))
    (subadditive : SubadditiveOn (∑ i, demand i) C) :
    C (projectedLoad G J source target paths demand v) ≤
      ∑ j, C (rawLoad G J source target paths demand v j) := by
  classical
  rw [← sum_assignedLoad G J source target paths demand anchor v]
  refine (subadditive_sum subadditive h0 Finset.univ
    (assignedLoad G J source target paths demand anchor v)
    (fun j _ => assignedLoad_nonneg G J source target paths demand anchor hd v j)
    (by rw [sum_assignedLoad]; exact projectedLoad_le_total G J source target paths demand hd v)).trans ?_
  apply Finset.sum_le_sum
  intro j _
  have small := assignedLoad_le_rawLoad G J source target paths demand anchor hd v j
  have raw_bound := rawLoad_le_total G J source target paths demand hd v j
  exact mono ⟨assignedLoad_nonneg G J source target paths demand anchor hd v j, small.trans raw_bound⟩
    ⟨rawLoad_nonneg G J source target paths demand hd v j, raw_bound⟩ small

end Routing
end BuyAtBulkTight.Tariff
