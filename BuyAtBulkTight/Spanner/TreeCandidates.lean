import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Affordable candidate links in an actual tree

The polynomial candidate set of all pairs with bottleneck at most their
minimum endpoint price attains every cluster cut activity. This proves
candidate completeness from actual tree paths, rather than assuming it.
-/

namespace BuyAtBulkTight.Spanner
open SimpleGraph
variable {V C : Type*} {G : SimpleGraph V}

def walkBottleneck (price : V → ℝ) {s t : V} : G.Walk s t → ℝ
  | .nil => 0
  | .cons' x y _ _ q => max (min (price x) (price y)) (walkBottleneck price q)

theorem walkBottleneck_nonneg (price : V → ℝ) {s t : V} (q : G.Walk s t) :
    0 ≤ walkBottleneck price q := by
  induction q with
  | nil => exact le_rfl
  | cons e q ih => exact ih.trans (le_max_right _ _)

theorem walkBottleneck_append (price : V → ℝ) {s t u : V}
    (p : G.Walk s t) (q : G.Walk t u) :
    walkBottleneck price (p.append q) =
      max (walkBottleneck price p) (walkBottleneck price q) := by
  induction p with
  | nil =>
    simpa [walkBottleneck] using (max_eq_right (walkBottleneck_nonneg price q)).symm
  | cons e p ih => simp only [Walk.cons_append, walkBottleneck, ih, max_assoc]

theorem affordable_prefix_exists (price : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (P : V → Prop) {s t : V} (q : G.Walk s t) (ht : P t)
    (hlow : ∀ v, ¬ P v → price v ≤ a) :
    ∃ (z : V) (pre : G.Walk s z) (post : G.Walk z t),
      q = pre.append post ∧ P z ∧ walkBottleneck price pre ≤ a := by
  classical
  induction q with
  | nil => exact ⟨_,.nil,.nil,rfl,ht,ha⟩
  | @cons x y t e q ih =>
    by_cases hx : P x
    · exact ⟨x,.nil,.cons e q,rfl,hx,ha⟩
    · obtain ⟨z,p,r,hqr,hz,hp⟩ := ih ht
      refine ⟨z,.cons e p,r,?_,hz,?_⟩
      · simp only [Walk.cons_append, ← hqr]
      · exact max_le ((min_le_left _ _).trans (hlow x hx)) hp

theorem next_high_prefix (price : V → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    {s t : V} (q : G.Walk s t) (hs : tau ≤ price s) (ht : tau ≤ price t)
    (hne : s ≠ t) :
    ∃ (z : V) (pre : G.Walk s z) (post : G.Walk z t),
      q = pre.append post ∧ tau ≤ price z ∧
      walkBottleneck price pre ≤ min (price s) (price z) ∧
      0 < pre.length := by
  classical
  cases q with
  | nil => exact False.elim (hne rfl)
  | @cons s y t e q =>
    by_cases hy : tau ≤ price y
    · refine ⟨y,e.toWalk,q,rfl,hy,?_,by simp⟩
      change max (min (price s) (price y)) 0 ≤ min (price s) (price y)
      exact max_le le_rfl (le_min (htau.trans hs) (htau.trans hy))
    · obtain ⟨z,p,r,hqr,hz,hp⟩ := affordable_prefix_exists price tau htau
        (fun v => tau ≤ price v) q ht (fun v hv => le_of_lt (lt_of_not_ge hv))
      refine ⟨z,.cons e p,r,?_,hz,?_,by simp⟩
      · simp only [Walk.cons_append, ← hqr]
      · apply (max_le ((min_le_right _ _).trans (le_of_lt (lt_of_not_ge hy))) hp).trans
        exact le_min hs hz

theorem affordable_cut_crossing (price : V → ℝ) (cluster : V → C)
    (tau : ℝ) (htau : 0 ≤ tau) {s t : V} (q : G.Walk s t)
    (hs : tau ≤ price s) (ht : tau ≤ price t) (hc : cluster s ≠ cluster t) :
    ∃ (x y : V) (before : G.Walk s x) (middle : G.Walk x y) (after : G.Walk y t),
      q = before.append (middle.append after) ∧
      cluster x = cluster s ∧ cluster y ≠ cluster s ∧
      tau ≤ min (price x) (price y) ∧
      walkBottleneck price middle ≤ min (price x) (price y) := by
  classical
  generalize hn : q.length = n
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    have hst : s ≠ t := fun h => hc (congrArg cluster h)
    obtain ⟨z,p,r,hqr,hz,hcheap,hpos⟩ := next_high_prefix price tau htau q hs ht hst
    by_cases hzs : cluster z = cluster s
    · have hlen : r.length < n := by
        have he := congrArg Walk.length hqr
        rw [Walk.length_append] at he
        omega
      obtain ⟨x,y,b,m,a,hr,hx,hy,hh,hch⟩ :=
        ih r.length hlen r hz ht (fun he => hc (hzs.symm.trans he)) rfl
      refine ⟨x,y,p.append b,m,a,?_,hx.trans hzs,?_,hh,hch⟩
      · rw [hqr,hr,Walk.append_assoc]
      · intro he
        exact hy (he.trans hzs.symm)
    · exact ⟨s,z,.nil,p,r,hqr,rfl,hzs,le_min hs hz,hcheap⟩

noncomputable def uniqueTreePath (hG : G.IsTree) (s t : V) : G.Walk s t :=
  Classical.choose (hG.existsUnique_path s t)

theorem uniqueTreePath_isPath (hG : G.IsTree) (s t : V) :
    (uniqueTreePath hG s t).IsPath :=
  (Classical.choose_spec (hG.existsUnique_path s t)).1

theorem uniqueTreePath_eq (hG : G.IsTree) {s t : V} (p : G.Walk s t)
    (hp : p.IsPath) : p = uniqueTreePath hG s t :=
  (Classical.choose_spec (hG.existsUnique_path s t)).2 p hp

theorem tree_candidate_crossing (hG : G.IsTree) (price : V → ℝ)
    (cluster : V → C) (tau : ℝ) (htau : 0 ≤ tau) (s t : V)
    (hs : tau ≤ price s) (ht : tau ≤ price t) (hc : cluster s ≠ cluster t) :
    ∃ x y, cluster x = cluster s ∧ cluster y ≠ cluster s ∧
      tau ≤ min (price x) (price y) ∧
      walkBottleneck price (uniqueTreePath hG x y) ≤ min (price x) (price y) := by
  obtain ⟨x,y,b,m,a,hpath,hx,hy,hh,hcheap⟩ :=
    affordable_cut_crossing price cluster tau htau (uniqueTreePath hG s t) hs ht hc
  have hp := uniqueTreePath_isPath hG s t
  rw [hpath] at hp
  have hm : m.IsPath := hp.of_append_right.of_append_left
  rw [uniqueTreePath_eq hG m hm] at hcheap
  exact ⟨x,y,hx,hy,hh,hcheap⟩

end BuyAtBulkTight.Spanner
