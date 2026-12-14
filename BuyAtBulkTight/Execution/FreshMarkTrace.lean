import BuyAtBulkTight.Execution.MarkedPrefixMachine

/-!
# Exact first marked-vertex witnesses using a timestamp array

Each visit writes the current row's stamp. A vertex is emitted precisely when
its prior stamp differs. The trace stores its original position as well as its
label; repeated occurrences preserve the first witness. This mathematical
state transition is refined by the indexed-array program in the next module.
-/

namespace BuyAtBulkTight.Execution.ExactRational

def freshMarkTrace (stamp position : Nat) (seen : List Nat) : List Nat → List Nat × List (Nat × Nat)
  | [] => (seen, [])
  | v :: nodes =>
    let next := freshMarkTrace stamp (position + 1) (seen.set v stamp) nodes
    (next.1, if seen.getD v 0 = stamp then next.2 else (v, position) :: next.2)

theorem set_getD (seen : List Nat) (index value : Nat) {j : Nat} (hj : j < seen.length) :
    (seen.set index value).getD j 0 = if index = j then value else seen.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_set]
  split_ifs
  · rfl
  · exact (List.getD_eq_getElem seen 0 hj).symm

@[simp] theorem freshMarkTrace_seen_length (stamp position : Nat) (seen nodes : List Nat) :
    (freshMarkTrace stamp position seen nodes).1.length = seen.length := by
  induction nodes generalizing position seen with
  | nil => rfl
  | cons v nodes ih => simpa only [freshMarkTrace, List.length_set] using ih (position + 1) (seen.set v stamp)

theorem freshMarkTrace_length_le (stamp position : Nat) (seen nodes : List Nat) :
    (freshMarkTrace stamp position seen nodes).2.length ≤ nodes.length := by
  induction nodes generalizing position seen with
  | nil => simp [freshMarkTrace]
  | cons v nodes ih =>
    have hh := ih (position + 1) (seen.set v stamp)
    simp only [freshMarkTrace, List.length_cons]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem freshMarkTrace_seen_iff (stamp position : Nat) (seen nodes : List Nat)
    (hvalid : ∀ v ∈ nodes, v < seen.length) {v : Nat} (hv : v < seen.length) :
    (freshMarkTrace stamp position seen nodes).1.getD v 0 = stamp ↔
      seen.getD v 0 = stamp ∨ v ∈ nodes := by
  induction nodes generalizing position seen with
  | nil => simp [freshMarkTrace]
  | cons u nodes ih =>
    have hvs : ∀ z ∈ nodes, z < (seen.set u stamp).length := by
      intro z hz
      simpa using hvalid z (by simp [hz])
    simp only [freshMarkTrace]
    rw [ih (position + 1) (seen.set u stamp) hvs (by simpa using hv), set_getD seen u stamp hv]
    by_cases he : u = v
    · subst u
      simp
    · simp only [he, ite_false, List.mem_cons, Ne.symm he, false_or]

theorem freshMarkTrace_nodes_iff (stamp position : Nat) (seen nodes : List Nat)
    (hvalid : ∀ v ∈ nodes, v < seen.length) {v : Nat} (hv : v < seen.length) :
    v ∈ (freshMarkTrace stamp position seen nodes).2.map Prod.fst ↔
      v ∈ nodes ∧ seen.getD v 0 ≠ stamp := by
  induction nodes generalizing position seen with
  | nil => simp [freshMarkTrace]
  | cons u nodes ih =>
    have hvs : ∀ z ∈ nodes, z < (seen.set u stamp).length := by
      intro z hz
      simpa using hvalid z (by simp [hz])
    have hi := ih (position + 1) (seen.set u stamp) hvs (by simpa using hv)
    rw [set_getD seen u stamp hv] at hi
    by_cases he : u = v
    · subst u
      simp only [ite_true, ne_self_iff_false, and_false] at hi
      simp only [freshMarkTrace]
      split_ifs with hs
      · simpa only [List.mem_cons, eq_self_iff_true, true_or, true_and, hs,
          ne_self_iff_false] using hi
      · simp only [List.map_cons, List.mem_cons, true_or, true_and]
        exact iff_of_true trivial hs
    · simp only [he, ite_false] at hi
      simp only [freshMarkTrace]
      split_ifs with hs
      · simpa only [List.mem_cons, Ne.symm he, false_or] using hi
      · simpa only [List.map_cons, List.mem_cons, Ne.symm he, false_or] using hi

theorem freshMarkTrace_witness (stamp position : Nat) (seen nodes : List Nat)
    {v witnessPosition : Nat} (hm : (v, witnessPosition) ∈ (freshMarkTrace stamp position seen nodes).2) :
    ∃ j, ∃ hj : j < nodes.length, witnessPosition = position + j ∧ nodes[j] = v := by
  induction nodes generalizing position seen with
  | nil => simp [freshMarkTrace] at hm
  | cons u nodes ih =>
    simp only [freshMarkTrace] at hm
    by_cases hs : seen.getD u 0 = stamp
    · simp only [hs, ite_true] at hm
      obtain ⟨j, hj, hat, hnode⟩ := ih (position + 1) (seen.set u stamp) hm
      exact ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, by simpa using hnode⟩
    · simp only [hs, ite_false, List.mem_cons] at hm
      rcases hm with he | hm
      · cases he
        exact ⟨0, by simp, by simp, rfl⟩
      · obtain ⟨j, hj, hat, hnode⟩ := ih (position + 1) (seen.set u stamp) hm
        exact ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, by simpa using hnode⟩

theorem freshMarkTrace_nodes_subset (stamp position : Nat) (seen nodes : List Nat)
    {v : Nat} (hm : v ∈ (freshMarkTrace stamp position seen nodes).2.map Prod.fst) : v ∈ nodes := by
  obtain ⟨⟨v, witnessPosition⟩, hmem, rfl⟩ := List.mem_map.mp hm
  obtain ⟨j, hj, _, he⟩ := freshMarkTrace_witness stamp position seen nodes hmem
  exact he ▸ List.getElem_mem hj

theorem freshMarkTrace_nodes_nodup (stamp position : Nat) (seen nodes : List Nat)
    (hvalid : ∀ v ∈ nodes, v < seen.length) :
    ((freshMarkTrace stamp position seen nodes).2.map Prod.fst).Nodup := by
  induction nodes generalizing position seen with
  | nil => simp [freshMarkTrace]
  | cons v nodes ih =>
    have hv : v < seen.length := hvalid v (by simp)
    have hvs : ∀ u ∈ nodes, u < (seen.set v stamp).length := by
      intro u hu
      simpa using hvalid u (by simp [hu])
    have hd := ih (position + 1) (seen.set v stamp) hvs
    have hnot : v ∉ (freshMarkTrace stamp (position + 1) (seen.set v stamp) nodes).2.map Prod.fst := by
      rw [freshMarkTrace_nodes_iff _ _ _ _ hvs (by simpa using hv), set_getD seen v stamp hv]
      simp
    simp only [freshMarkTrace]
    split_ifs
    · exact hd
    · simpa only [List.map_cons, List.nodup_cons] using And.intro hnot hd

end BuyAtBulkTight.Execution.ExactRational
