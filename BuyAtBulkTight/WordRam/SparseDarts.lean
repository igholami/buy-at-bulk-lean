import BuyAtBulkTight.WordRam.DartKeys

/-! A concrete request carrier: original vertices keep their input IDs,
edge j gets ID n+j, and the two terminal leaves get n+m and n+m+1.
Only the actual m input edges and these two leaves are enumerated. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def fourDart (firstLeft firstRight secondLeft secondRight part : ℕ) : ℕ × ℕ :=
  if part = 0 then (firstLeft, firstRight)
  else if part = 1 then (firstRight, firstLeft)
  else if part = 2 then (secondLeft, secondRight)
  else (secondRight, secondLeft)

theorem fourDart_bounds (vertices firstLeft firstRight secondLeft secondRight part : ℕ)
    (firstLeftBound : firstLeft < vertices) (firstRightBound : firstRight < vertices)
    (secondLeftBound : secondLeft < vertices) (secondRightBound : secondRight < vertices) :
    (fourDart firstLeft firstRight secondLeft secondRight part).1 < vertices ∧
      (fourDart firstLeft firstRight secondLeft secondRight part).2 < vertices := by
  unfold fourDart
  split_ifs <;> exact ⟨by assumption, by assumption⟩

theorem fourDart_mem (a b c d part : ℕ) :
    fourDart a b c d part ∈ [(a, b), (b, a), (c, d), (d, c)] := by
  unfold fourDart
  split_ifs <;> simp

theorem fourDart_range (a b c d : ℕ) (dart : ℕ × ℕ) :
    (∃ part < 4, fourDart a b c d part = dart) ↔
      dart ∈ [(a, b), (b, a), (c, d), (d, c)] := by
  constructor
  · rintro ⟨part, _, rfl⟩
    exact fourDart_mem a b c d part
  · intro member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

def sparseDartAt (vertices : ℕ) (edges : List (ℕ × ℕ)) (source target index : ℕ) : ℕ × ℕ :=
  if index < 4 * edges.length then
    let edge := edges.getD (index / 4) (0, 0)
    fourDart edge.1 (vertices + index / 4) edge.2 (vertices + index / 4) (index % 4)
  else fourDart source (vertices + edges.length) target (vertices + edges.length + 1) (index % 4)

def sparseDarts (vertices : ℕ) (edges : List (ℕ × ℕ)) (source target : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun index : Fin (4 * edges.length + 4) => sparseDartAt vertices edges source target index.val

theorem sparseDarts_length (vertices : ℕ) (edges : List (ℕ × ℕ)) (source target : ℕ) :
    (sparseDarts vertices edges source target).length = 4 * edges.length + 4 := List.length_ofFn

theorem sparseDartAt_edge (vertices : ℕ) (edges : List (ℕ × ℕ)) (source target index part : ℕ)
    (edgeBound : index < edges.length) (partBound : part < 4) :
    sparseDartAt vertices edges source target (4 * index + part) =
      fourDart edges[index].1 (vertices + index) edges[index].2 (vertices + index) part := by
  have inside : 4 * index + part < 4 * edges.length := by omega
  have divide : (4 * index + part) / 4 = index := by omega
  have remainder : (4 * index + part) % 4 = part := by omega
  simp only [sparseDartAt, inside, ite_true, divide, remainder, List.getD_eq_getElem _ _ edgeBound]

theorem sparseDartAt_terminal (vertices : ℕ) (edges : List (ℕ × ℕ)) (source target part : ℕ)
    (partBound : part < 4) :
    sparseDartAt vertices edges source target (4 * edges.length + part) =
      fourDart source (vertices + edges.length) target (vertices + edges.length + 1) part := by
  have outside : ¬ 4 * edges.length + part < 4 * edges.length := by omega
  have remainder : (4 * edges.length + part) % 4 = part := by omega
  simp only [sparseDartAt, outside, ite_false, remainder]

theorem sparseDartAt_bounds (vertices : ℕ) (edges : List (ℕ × ℕ)) (source target index : ℕ)
    (endpoints : ∀ edge ∈ edges, edge.1 < vertices ∧ edge.2 < vertices)
    (sourceBound : source < vertices) (targetBound : target < vertices) :
    (sparseDartAt vertices edges source target index).1 < vertices + edges.length + 2 ∧
      (sparseDartAt vertices edges source target index).2 < vertices + edges.length + 2 := by
  by_cases inside : index < 4 * edges.length
  · have edgeBound : index / 4 < edges.length := by omega
    have bounds := endpoints edges[index / 4] (List.getElem_mem edgeBound)
    simp only [sparseDartAt, inside, ite_true, List.getD_eq_getElem _ _ edgeBound]
    exact fourDart_bounds _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · simp only [sparseDartAt, inside, ite_false]
    exact fourDart_bounds _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem sparseDarts_bounds (vertices : ℕ) (edges : List (ℕ × ℕ)) (source target : ℕ)
    (endpoints : ∀ edge ∈ edges, edge.1 < vertices ∧ edge.2 < vertices)
    (sourceBound : source < vertices) (targetBound : target < vertices) :
    ∀ dart ∈ sparseDarts vertices edges source target,
      dart.1 < vertices + edges.length + 2 ∧ dart.2 < vertices + edges.length + 2 := by
  intro dart member
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
  exact sparseDartAt_bounds vertices edges source target index.val endpoints sourceBound targetBound

theorem sparseDarts_mem (vertices : ℕ) (edges : List (ℕ × ℕ)) (source target : ℕ) (dart : ℕ × ℕ) :
    dart ∈ sparseDarts vertices edges source target ↔
      (∃ index, ∃ bound : index < edges.length,
        dart ∈ [(edges[index].1, vertices + index), (vertices + index, edges[index].1),
          (edges[index].2, vertices + index), (vertices + index, edges[index].2)]) ∨
      dart ∈ [(source, vertices + edges.length), (vertices + edges.length, source),
        (target, vertices + edges.length + 1), (vertices + edges.length + 1, target)] := by
  constructor
  · intro member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    by_cases inside : index.val < 4 * edges.length
    · have edgeBound : index.val / 4 < edges.length := by omega
      left
      refine ⟨index.val / 4, edgeBound, ?_⟩
      simp only [sparseDartAt, inside, ite_true, List.getD_eq_getElem _ _ edgeBound]
      exact fourDart_mem _ _ _ _ _
    · right
      simp only [sparseDartAt, inside, ite_false]
      exact fourDart_mem _ _ _ _ _
  · rintro (⟨index, bound, member⟩ | member)
    · obtain ⟨part, partBound, equal⟩ := (fourDart_range _ _ _ _ _).mpr member
      apply List.mem_ofFn.mpr
      refine ⟨⟨4 * index + part, by omega⟩, ?_⟩
      exact (sparseDartAt_edge vertices edges source target index part bound partBound).trans equal
    · obtain ⟨part, partBound, equal⟩ := (fourDart_range _ _ _ _ _).mpr member
      apply List.mem_ofFn.mpr
      refine ⟨⟨4 * edges.length + part, by omega⟩, ?_⟩
      exact (sparseDartAt_terminal vertices edges source target part partBound).trans equal

#print axioms sparseDarts_length
#print axioms sparseDarts_mem
#print axioms sparseDarts_bounds

end BuyAtBulkTight.WordRam
