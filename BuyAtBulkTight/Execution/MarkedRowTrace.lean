import BuyAtBulkTight.Execution.FreshMarkTrace
import BuyAtBulkTight.Execution.MarkedRowsMachine

/-!
# Distinct marks and saved original-path witnesses for one row

The timestamp state is shared across every path of the row. Prefix descriptors
retain their original record order, including zero-length unretained records.
Thus saved witness IDs refer to the original path records without reindexing.
-/

namespace BuyAtBulkTight.Execution.ExactRational

structure MarkWitness where
  vertex : Nat
  pathID : Nat
  position : Nat

def localMarkWitnesses (pathID : Nat) (marks : List (Nat × Nat)) : List MarkWitness :=
  marks.map fun mark => ⟨mark.1, pathID, mark.2⟩

def prefixSource (paths : List (List Nat × Nat)) : List Nat := (paths.map Prod.fst).flatten
def prefixSizes (paths : List (List Nat × Nat)) : List Nat := paths.map fun path => path.1.length
def prefixCounts (paths : List (List Nat × Nat)) : List Nat := paths.map Prod.snd
def prefixMarks (paths : List (List Nat × Nat)) : List Nat :=
  (paths.map fun path => path.1.take path.2).flatten

def markedRowTrace (stamp first : Nat) (seen : List Nat) : List (List Nat × Nat) → List Nat × List MarkWitness
  | [] => (seen, [])
  | path :: paths =>
    let firstRun := freshMarkTrace stamp 0 seen (path.1.take path.2)
    let rest := markedRowTrace stamp (first + 1) firstRun.1 paths
    (rest.1, localMarkWitnesses first firstRun.2 ++ rest.2)

@[simp] theorem localMarkWitnesses_vertices (pathID : Nat) (marks : List (Nat × Nat)) :
    (localMarkWitnesses pathID marks).map MarkWitness.vertex = marks.map Prod.fst := by
  simp only [localMarkWitnesses, List.map_map]

@[simp] theorem localMarkWitnesses_positions (pathID : Nat) (marks : List (Nat × Nat)) :
    (localMarkWitnesses pathID marks).map MarkWitness.position = marks.map Prod.snd := by
  simp only [localMarkWitnesses, List.map_map]

@[simp] theorem localMarkWitnesses_paths (pathID : Nat) (marks : List (Nat × Nat)) :
    (localMarkWitnesses pathID marks).map MarkWitness.pathID = List.replicate marks.length pathID := by
  simp only [localMarkWitnesses, List.map_map, Function.comp_def, List.map_const']

@[simp] theorem markedRowTrace_seen_length (stamp first : Nat) (seen : List Nat) (paths : List (List Nat × Nat)) :
    (markedRowTrace stamp first seen paths).1.length = seen.length := by
  induction paths generalizing first seen with
  | nil => rfl
  | cons path paths ih =>
    simpa only [markedRowTrace, freshMarkTrace_seen_length] using
      ih (first + 1) (freshMarkTrace stamp 0 seen (path.1.take path.2)).1

theorem markedRowTrace_length_le (stamp first : Nat) (seen : List Nat) (paths : List (List Nat × Nat)) :
    (markedRowTrace stamp first seen paths).2.length ≤ (prefixSource paths).length := by
  induction paths generalizing first seen with
  | nil => simp [markedRowTrace, prefixSource]
  | cons path paths ih =>
    have hl := freshMarkTrace_length_le stamp 0 seen (path.1.take path.2)
    have hr := ih (first + 1) (freshMarkTrace stamp 0 seen (path.1.take path.2)).1
    simp only [markedRowTrace, localMarkWitnesses, List.length_append, List.length_map,
      prefixSource, List.map_cons, List.flatten_cons, List.length_append] at *
    have ht : (path.1.take path.2).length ≤ path.1.length := List.length_take_le _ _
    omega

theorem markedRowTrace_seen_iff (stamp first : Nat) (seen : List Nat) (paths : List (List Nat × Nat))
    (hvalid : ∀ path ∈ paths, ∀ v ∈ path.1, v < seen.length) {v : Nat} (hv : v < seen.length) :
    (markedRowTrace stamp first seen paths).1.getD v 0 = stamp ↔
      seen.getD v 0 = stamp ∨ v ∈ prefixMarks paths := by
  induction paths generalizing first seen with
  | nil => simp [markedRowTrace, prefixMarks]
  | cons path paths ih =>
    have hl : ∀ u ∈ path.1.take path.2, u < seen.length :=
      fun u hu => hvalid path (by simp) u (List.mem_of_mem_take hu)
    have hr : ∀ p ∈ paths, ∀ u ∈ p.1, u < (freshMarkTrace stamp 0 seen (path.1.take path.2)).1.length := by
      simpa only [freshMarkTrace_seen_length] using fun p hp u hu => hvalid p (by simp [hp]) u hu
    simp only [markedRowTrace]
    rw [ih (first + 1) _ hr (by simpa using hv), freshMarkTrace_seen_iff _ _ _ _ hl hv]
    simp only [prefixMarks, List.map_cons, List.flatten_cons, List.mem_append, or_assoc]

theorem markedRowTrace_vertices_iff (stamp first : Nat) (seen : List Nat) (paths : List (List Nat × Nat))
    (hvalid : ∀ path ∈ paths, ∀ v ∈ path.1, v < seen.length) {v : Nat} (hv : v < seen.length) :
    v ∈ (markedRowTrace stamp first seen paths).2.map MarkWitness.vertex ↔
      v ∈ prefixMarks paths ∧ seen.getD v 0 ≠ stamp := by
  induction paths generalizing first seen with
  | nil => simp [markedRowTrace, prefixMarks]
  | cons path paths ih =>
    have hl : ∀ u ∈ path.1.take path.2, u < seen.length :=
      fun u hu => hvalid path (by simp) u (List.mem_of_mem_take hu)
    have hr : ∀ p ∈ paths, ∀ u ∈ p.1, u < (freshMarkTrace stamp 0 seen (path.1.take path.2)).1.length := by
      simpa only [freshMarkTrace_seen_length] using fun p hp u hu => hvalid p (by simp [hp]) u hu
    simp only [markedRowTrace, List.map_append, List.mem_append, localMarkWitnesses_vertices]
    rw [freshMarkTrace_nodes_iff _ _ _ _ hl hv, ih (first + 1) _ hr (by simpa using hv)]
    simp only [ne_eq]
    rw [freshMarkTrace_seen_iff _ _ _ _ hl hv]
    simp only [prefixMarks, List.map_cons, List.flatten_cons, List.mem_append]
    tauto

theorem markedRowTrace_witness (stamp first : Nat) (seen : List Nat) (paths : List (List Nat × Nat))
    {witness : MarkWitness} (hm : witness ∈ (markedRowTrace stamp first seen paths).2) :
    ∃ j, ∃ hj : j < paths.length,
      witness.pathID = first + j ∧ witness.position < paths[j].2 ∧
      ∃ hp : witness.position < paths[j].1.length, paths[j].1[witness.position] = witness.vertex := by
  induction paths generalizing first seen with
  | nil => simp [markedRowTrace] at hm
  | cons path paths ih =>
    simp only [markedRowTrace, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨⟨v, position⟩, hv, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, he, hnode⟩ := freshMarkTrace_witness stamp 0 seen (path.1.take path.2) hv
      have hp : j < path.1.length := lt_of_lt_of_le hj (List.length_take_le _ _)
      have ht : j < path.2 := by
        rw [List.length_take] at hj
        omega
      have hjpos : position = j := by simpa using he
      subst position
      refine ⟨0, by simp, by simp, ?_, hp, ?_⟩
      · exact ht
      · simpa only [List.getElem_cons_zero, List.getElem_take] using hnode
    · obtain ⟨j, hj, hid, ht, hp, hnode⟩ := ih (first + 1)
        (freshMarkTrace stamp 0 seen (path.1.take path.2)).1 hm
      refine ⟨j + 1, by simpa using Nat.succ_lt_succ hj, by omega, ?_, ?_, ?_⟩
      · simpa using ht
      · simpa using hp
      · simpa using hnode

theorem markedRowTrace_vertices_nodup (stamp first : Nat) (seen : List Nat) (paths : List (List Nat × Nat))
    (hvalid : ∀ path ∈ paths, ∀ v ∈ path.1, v < seen.length) :
    ((markedRowTrace stamp first seen paths).2.map MarkWitness.vertex).Nodup := by
  induction paths generalizing first seen with
  | nil => simp [markedRowTrace]
  | cons path paths ih =>
    have hl : ∀ u ∈ path.1.take path.2, u < seen.length :=
      fun u hu => hvalid path (by simp) u (List.mem_of_mem_take hu)
    have hr : ∀ p ∈ paths, ∀ u ∈ p.1, u < (freshMarkTrace stamp 0 seen (path.1.take path.2)).1.length := by
      simpa only [freshMarkTrace_seen_length] using fun p hp u hu => hvalid p (by simp [hp]) u hu
    have hlocal := freshMarkTrace_nodes_nodup stamp 0 seen (path.1.take path.2) hl
    have hrest := ih (first + 1) (freshMarkTrace stamp 0 seen (path.1.take path.2)).1 hr
    simp only [markedRowTrace, List.map_append, localMarkWitnesses_vertices, List.nodup_append]
    refine ⟨hlocal, hrest, ?_⟩
    intro u hu v hv he
    subst v
    have hum := freshMarkTrace_nodes_subset stamp 0 seen (path.1.take path.2) hu
    have hub := hl u hum
    have hnew := (freshMarkTrace_seen_iff stamp 0 seen (path.1.take path.2) hl hub).mpr (Or.inr hum)
    exact ((markedRowTrace_vertices_iff stamp (first + 1) _ paths hr (by simpa using hub)).mp hv).2 hnew

def preparedMarkedPaths (prices : List Nat) (target factor cutoff : Nat) (records : List MarkedPathRecord) :
    List (List Nat × Nat) :=
  records.map fun r => (r.path, (markedRecordPrefix prices target factor cutoff r).length)

theorem preparedMarkedPaths_counts (prices : List Nat) (target factor cutoff : Nat) (records : List MarkedPathRecord) :
    prefixCounts (preparedMarkedPaths prices target factor cutoff records) =
      rowPrefixLengths prices target factor cutoff records := by
  simp only [prefixCounts, preparedMarkedPaths, rowPrefixLengths, List.map_map]

theorem preparedMarkedPaths_source (prices : List Nat) (target factor cutoff : Nat) (records : List MarkedPathRecord) :
    prefixSource (preparedMarkedPaths prices target factor cutoff records) = rowSource records := by
  simp only [prefixSource, preparedMarkedPaths, rowSource, rowPaths, List.map_map]

theorem preparedMarkedPaths_valid (prices : List Nat) (target factor cutoff : Nat) (records : List MarkedPathRecord) :
    ∀ path ∈ preparedMarkedPaths prices target factor cutoff records, path.2 ≤ path.1.length := by
  intro path hp
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
  exact integerThresholdPrefix_length_le _ _ _

theorem preparedMarkedPaths_marks (prices : List Nat) (target factor cutoff : Nat) (records : List MarkedPathRecord) :
    prefixMarks (preparedMarkedPaths prices target factor cutoff records) =
      (records.map (markedRecordPrefix prices target factor cutoff)).flatten := by
  simp only [prefixMarks, preparedMarkedPaths, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact integerThresholdPrefix_eq_take _ _ _

end BuyAtBulkTight.Execution.ExactRational
