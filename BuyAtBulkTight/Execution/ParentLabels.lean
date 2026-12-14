import BuyAtBulkTight.Execution.PrivateParentArrays
import Mathlib.Data.List.Chain

/-!
# Original graph labels on the stored physical parent edges

Physical indices distinguish equal-labelled copies. Appending a path chain keeps
the label relation on every actual stored parent edge. Taking the relation to be
equality or original-graph adjacency permits precisely the paper's dummy edges.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

def ParentLabels (R : Nat → Nat → Prop) (labels parents : List Nat) : Prop :=
  labels.length = parents.length ∧
    ∀ i < parents.length, R (labels.getD (parents.getD i 0) 0) (labels.getD i 0)

theorem ParentLabels.adj {R : Nat → Nat → Prop} (hsymm : Symmetric R)
    {labels parents : List Nat} (hlabels : ParentLabels R labels parents)
    {a b : Nat} (hab : (parentGraph parents).Adj a b) :
    R (labels.getD a 0) (labels.getD b 0) := by
  obtain ⟨_, ⟨ha, hget⟩ | ⟨hb, hget⟩⟩ := hab
  · have hh := hlabels.2 a ha
    rw [hget] at hh
    exact hsymm hh
  · have hh := hlabels.2 b hb
    rwa [hget] at hh

theorem chain_previous_label {R : Nat → Nat → Prop} {label : Nat} {xs : List Nat}
    (hchain : (label :: xs).IsChain R) {i : Nat} (hi : i < xs.length) :
    R (if i = 0 then label else xs.getD (i - 1) 0) (xs.getD i 0) := by
  have hh := (List.isChain_iff_getElem.mp hchain) i (by simp; omega)
  cases i with
  | zero =>
    simpa only [ite_true, List.getElem_cons_zero, List.getElem_cons_succ,
      List.getD_eq_getElem _ _ hi] using hh
  | succ i =>
    simpa only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, List.getElem_cons_succ,
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (show i < xs.length by omega)] using hh

theorem ParentLabels.append_chain {R : Nat → Nat → Prop} {labels parents : List Nat}
    (hlabels : ParentLabels R labels parents) (hvalid : ParentValid parents)
    (attachment : Nat) (ha : attachment < parents.length) (xs : List Nat)
    (hchain : (labels.getD attachment 0 :: xs).IsChain R) :
    ParentLabels R (labels ++ xs) (parents ++ chainParents parents.length attachment xs.length) := by
  have hlength := hlabels.1
  refine ⟨by simpa using hlabels.1, ?_⟩
  intro i hi
  by_cases hbefore : i < parents.length
  · have hil : i < labels.length := by omega
    have hp : parents.getD i 0 < labels.length := (hvalid i hbefore).trans_lt hil
    rw [List.getD_append _ _ _ _ hbefore, List.getD_append _ _ _ _ hp,
      List.getD_append _ _ _ _ hil]
    exact hlabels.2 i hbefore
  · have ht : i - parents.length < xs.length := by
      simp only [List.length_append, chainParents_length] at hi
      omega
    have hparent : (parents ++ chainParents parents.length attachment xs.length).getD i 0 =
        if i - parents.length = 0 then attachment else parents.length + (i - parents.length) - 1 := by
      rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_eq_getElem _ _ (by simpa using ht), chainParents_getElem _ _ _ ht]
    rw [hparent]
    have hh := chain_previous_label hchain ht
    have htarget : (labels ++ xs).getD i 0 = xs.getD (i - parents.length) 0 := by
      rw [List.getD_append_right _ _ _ _ (by omega), hlabels.1]
    rw [htarget]
    by_cases hz : i - parents.length = 0
    · rw [if_pos hz, List.getD_append _ _ _ _ (by omega)]
      simpa only [hz, ite_true] using hh
    · rw [if_neg hz, List.getD_append_right _ _ _ _ (by omega), hlabels.1]
      have he : parents.length + (i - parents.length) - 1 - parents.length = i - parents.length - 1 := by omega
      rw [he]
      simpa only [if_neg hz] using hh

open BuyAtBulkTight.Execution.CompactIntervals

theorem ParentLabels.append_branches {R : Nat → Nat → Prop} {labels parents : List Nat}
    (hlabels : ParentLabels R labels parents) (hvalid : ParentValid parents)
    (root : Nat) (hr : root < parents.length) (source : List Nat) (ds : List Interval)
    (hchains : ∀ d ∈ ds, (labels.getD root 0 :: view source d).IsChain R) :
    ParentLabels R (labels ++ expand source ds) (parents ++ branchParents parents.length root ds) := by
  induction ds generalizing labels parents with
  | nil => simpa [expand, branchParents] using hlabels
  | cons d ds ih =>
    have hlength := hlabels.1
    have hfirst : ParentLabels R (labels ++ view source d)
        (parents ++ chainParents parents.length root d.length) := by
      simpa only [view_length] using hlabels.append_chain hvalid root hr (view source d) (hchains d (by simp))
    have hv := hvalid.append_chain root d.length hr.le
    have hroot : root < (parents ++ chainParents parents.length root d.length).length := by simp; omega
    have htail : ∀ e ∈ ds, ((labels ++ view source d).getD root 0 :: view source e).IsChain R := by
      intro e he
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hchains e (by simp [he])
    have hh := ih hfirst hv hroot htail
    simpa only [expand_cons, branchParents, List.length_append, chainParents_length,
      view_length, List.append_assoc] using hh

theorem ParentLabels.append_root {R : Nat → Nat → Prop} {labels parents : List Nat}
    (hlabels : ParentLabels R labels parents) (hvalid : ParentValid parents)
    (label : Nat) (hrefl : R label label) :
    ParentLabels R (labels ++ [label]) (parents ++ [parents.length]) := by
  have hlength := hlabels.1
  refine ⟨by simp [hlabels.1], ?_⟩
  intro i hi
  by_cases hb : i < parents.length
  · have hiLabels : i < labels.length := by omega
    have hp : parents.getD i 0 < labels.length := (hvalid i hb).trans_lt hiLabels
    rw [List.getD_append _ _ _ _ hb, List.getD_append _ _ _ _ hp,
      List.getD_append _ _ _ _ hiLabels]
    exact hlabels.2 i hb
  · have he : i = parents.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp only [Nat.sub_self, List.getD_cons_zero]
    have hlast : (labels ++ [label]).getD parents.length 0 = label := by
      rw [← hlabels.1, List.getD_append_right _ _ _ _ le_rfl]
      simp
    rwa [hlast]

end BuyAtBulkTight.Execution.PhysicalForest
