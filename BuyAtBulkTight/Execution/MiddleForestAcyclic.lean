import BuyAtBulkTight.Execution.MiddleForestArrays
import Mathlib.Data.List.Nodup

/-!
# Acyclicity of the actual complete physical middle output

Final attachment edges are indexed by their actual output-array positions. The
plan-ID list is proved equal to the original selected-ID list, so no written edge
is silently discarded by decoding only one representative of a repeated ID.
The original simple selected forest and the preserved endpoint owners imply
acyclicity of the parent-array graph together with every recorded final edge.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Spanner

variable {C E : Type} [DecidableEq C] [DecidableEq E]

def planLinks (links : LinkSystem C E) (plans : List (MiddlePlan E)) :
    LinkSystem C (Fin plans.length) where
  left i := links.left plans[i.val].id
  right i := links.right plans[i.val].id

theorem plan_id_mem {plans : List (MiddlePlan E)} {selected : Finset E}
    (hids : plans.map MiddlePlan.id = selected.toList) (i : Fin plans.length) : plans[i.val].id ∈ selected := by
  have hm : plans[i.val].id ∈ plans.map MiddlePlan.id := List.mem_map.mpr ⟨plans[i.val], List.getElem_mem i.isLt, rfl⟩
  rwa [hids, Finset.mem_toList] at hm

theorem plan_id_injective {plans : List (MiddlePlan E)} {selected : Finset E}
    (hids : plans.map MiddlePlan.id = selected.toList) :
    Function.Injective (fun i : Fin plans.length => plans[i.val].id) := by
  have hn : (plans.map MiddlePlan.id).Nodup := hids ▸ selected.nodup_toList
  intro i j hij
  apply Fin.ext
  apply (hn.getElem_inj_iff (hi := by simpa using i.isLt) (hj := by simpa using j.isLt)).mp
  simpa only [List.getElem_map] using hij

theorem planLinks_simple (links : LinkSystem C E) {plans : List (MiddlePlan E)} {selected : Finset E}
    (hids : plans.map MiddlePlan.id = selected.toList) (hsimple : MergeForest.SelectedSimple links selected) :
    MergeForest.SelectedSimple (planLinks links plans) Finset.univ := by
  constructor
  · intro i hi
    exact hsimple.nonloop _ (plan_id_mem hids i)
  · intro i hi j hj hsame
    apply plan_id_injective hids
    exact hsimple.unique _ (plan_id_mem hids i) _ (plan_id_mem hids j) hsame

theorem planLinks_selectedGraph_le (links : LinkSystem C E) {plans : List (MiddlePlan E)} {selected : Finset E}
    (hids : plans.map MiddlePlan.id = selected.toList) :
    (planLinks links plans).selectedGraph Finset.univ ≤ links.selectedGraph selected := by
  intro a b hab
  obtain ⟨hne, ⟨i, hi, ha, hb⟩ | ⟨i, hi, ha, hb⟩⟩ := hab
  · exact ⟨hne, Or.inl ⟨plans[i.val].id, plan_id_mem hids i, ha, hb⟩⟩
  · exact ⟨hne, Or.inr ⟨plans[i.val].id, plan_id_mem hids i, ha, hb⟩⟩

def writtenAttachments (first : Nat) (plans : List (MiddlePlan E)) : SimpleGraph Nat :=
  MergeForest.addedGraph (Finset.univ : Finset (Fin plans.length))
    (fun i => ((middleEnds first plans)[i.val]'(by simpa using i.isLt)).2)

theorem writtenAttachments_ids (first : Nat) {plans : List (MiddlePlan E)} {selected : Finset E}
    (hids : plans.map MiddlePlan.id = selected.toList) :
    (middleEnds first plans).map Prod.fst = selected.toList := by
  rw [middleEnds_ids, hids]

theorem assembled_middle_forest_acyclic (links : LinkSystem C E)
    (forest : OwnedParents (Option C)) (plans : List (MiddlePlan E)) (selected : Finset E)
    (hbefore : ∀ p ∈ plans, p.Before forest.parents.length)
    (hids : plans.map MiddlePlan.id = selected.toList)
    (howners : ∀ p ∈ plans,
      forest.owner p.left = some (links.left p.id) ∧ forest.owner p.right = some (links.right p.id))
    (hsimple : MergeForest.SelectedSimple links selected)
    (hforest : (links.selectedGraph selected).IsAcyclic) :
    (parentGraph (forest.parents ++ middleParents forest.parents.length plans) ⊔
      writtenAttachments forest.parents.length plans).IsAcyclic := by
  rw [← forest.addMiddles_parents plans hbefore]
  apply owned_replacement_acyclic (planLinks links plans) (forest.addMiddles plans hbefore)
    (fun i => ((middleEnds forest.parents.length plans)[i.val]'(by simpa using i.isLt)).2)
    Finset.univ _ (planLinks_simple links hids hsimple)
    (hforest.anti (planLinks_selectedGraph_le links hids))
  intro i hi
  have he := forest.addMiddles_end_owners plans hbefore i.isLt
  have ho := howners plans[i.val] (List.getElem_mem i.isLt)
  exact ⟨he.1.trans ho.1, he.2.trans ho.2⟩

end BuyAtBulkTight.Execution.PhysicalForest
