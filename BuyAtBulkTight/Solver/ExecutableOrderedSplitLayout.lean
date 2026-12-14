import BuyAtBulkTight.Solver.ExecutableSplitNumbering
import BuyAtBulkTight.Solver.ExecutableOrderedSplitInput
import BuyAtBulkTight.Solver.ExecutableFirstInputLayout

set_option autoImplicit false

/-!
# Exact records for the explicitly ordered split network

The physical input writer's resource records and directed-arc records are
identified, in their actual order, with the native split-network instance.
The proof-side canonical model has exactly this encoding. No permutation
is executed and no second optimal flow is selected by these equalities.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedSplitLayout

open Sequential ExecutableGraphRecords ExecutableSplitNumbering
open ExecutableOrderedResourceArcs (VertexRecord)

theorem resource_get_even (M start : ℕ) (vertices : List VertexRecord)
    (i : ℕ) (within : i < vertices.length) :
    (ExecutableOrderedResourceArcs.resourceArcs M start vertices)[2 * i]'(by
      rw [ExecutableOrderedResourceArcs.resourceArcs_length]; omega) =
      ExecutableOrderedResourceArcs.firstArc M (start + i) vertices[i] := by
  induction vertices generalizing start i with
  | nil => simp at within
  | cons vertex vertices induction =>
      cases i with
      | zero => rfl
      | succ i =>
          have tailWithin : i < vertices.length := by
            simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within
          have index : 2 * (i + 1) = 2 * i + 2 := by omega
          simp only [index, ExecutableOrderedResourceArcs.resourceArcs, List.getElem_cons_succ]
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              induction (start + 1) i tailWithin

theorem resource_get_odd (M start : ℕ) (vertices : List VertexRecord)
    (i : ℕ) (within : i < vertices.length) :
    (ExecutableOrderedResourceArcs.resourceArcs M start vertices)[2 * i + 1]'(by
      rw [ExecutableOrderedResourceArcs.resourceArcs_length]; omega) =
      ExecutableOrderedResourceArcs.secondArc M (start + i) vertices[i] := by
  induction vertices generalizing start i with
  | nil => simp at within
  | cons vertex vertices induction =>
      cases i with
      | zero => rfl
      | succ i =>
          have tailWithin : i < vertices.length := by
            simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within
          have index : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
          simp only [index, ExecutableOrderedResourceArcs.resourceArcs, List.getElem_cons_succ]
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              induction (start + 1) i tailWithin

variable {n d : ℕ}

def vertexRecord (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (v : Fin n) : VertexRecord :=
  ⟨openingUnits M x v, (buying v).toNat, (rental v).toNat⟩

def vertexRecords (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) : List VertexRecord :=
  List.ofFn (vertexRecord M x buying rental)

def dartRecords (G : SimpleGraph (Fin n)) (dartOrder : G.Dart ≃ Fin d) : List (ℕ × ℕ) :=
  List.ofFn (fun i => ((dartOrder.symm i).fst.val, (dartOrder.symm i).snd.val))

@[simp] theorem vertexRecords_length (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) :
    (vertexRecords M x buying rental).length = n := List.length_ofFn

@[simp] theorem dartRecords_length (G : SimpleGraph (Fin n)) (dartOrder : G.Dart ≃ Fin d) :
    (dartRecords G dartOrder).length = d := List.length_ofFn

variable (G : SimpleGraph (Fin n)) (dartOrder : G.Dart ≃ Fin d)
    (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n)

theorem first_record (v : Fin n) (ha : ∀ u, 0 ≤ rental u) :
    ExecutableFirstInputLayout.fromEdge
      (ExecutableFinNetworkEncoding.edgeData (network G dartOrder M x buying rental s t)
        (arcNumber G dartOrder (.inl (v, false)))) =
      ExecutableOrderedResourceArcs.firstArc M v.val (vertexRecord M x buying rental v) := by
  simp only [ExecutableFirstInputLayout.fromEdge, ExecutableFinNetworkEncoding.edgeData,
    network, ExecutableNetworkIsomorphism.reindex, Equiv.symm_apply_apply,
    splitNetwork, splitTail, splitHead, splitCapacity, splitCost, Bool.false_eq_true,
    ↓reduceIte, Int.add_zero, vertexNumber_false, vertexNumber_true,
    ExecutableOrderedResourceArcs.firstArc, vertexRecord, Int.toNat_natCast,
    Int.toNat_of_nonneg (ha v)]

theorem second_record (v : Fin n) (hb : ∀ u, 0 ≤ buying u) (ha : ∀ u, 0 ≤ rental u) :
    ExecutableFirstInputLayout.fromEdge
      (ExecutableFinNetworkEncoding.edgeData (network G dartOrder M x buying rental s t)
        (arcNumber G dartOrder (.inl (v, true)))) =
      ExecutableOrderedResourceArcs.secondArc M v.val (vertexRecord M x buying rental v) := by
  simp only [ExecutableFirstInputLayout.fromEdge, ExecutableFinNetworkEncoding.edgeData,
    network, ExecutableNetworkIsomorphism.reindex, Equiv.symm_apply_apply,
    splitNetwork, splitTail, splitHead, splitCapacity, splitCost, ↓reduceIte,
    vertexNumber_false, vertexNumber_true, ExecutableOrderedResourceArcs.secondArc,
    vertexRecord, Int.toNat_mul, Int.toNat_natCast, Nat.cast_add,
    Int.toNat_of_nonneg (ha v), Int.toNat_of_nonneg (hb v)]
  rfl

theorem transit_record (dart : G.Dart) :
    ExecutableFirstInputLayout.fromEdge
      (ExecutableFinNetworkEncoding.edgeData (network G dartOrder M x buying rental s t)
        (arcNumber G dartOrder (.inr dart))) =
      ExecutableOrderedTransitArcs.arc M (dart.fst.val, dart.snd.val) := by
  simp only [ExecutableFirstInputLayout.fromEdge, ExecutableFinNetworkEncoding.edgeData,
    network, ExecutableNetworkIsomorphism.reindex, Equiv.symm_apply_apply,
    splitNetwork, splitTail, splitHead, splitCapacity, splitCost,
    vertexNumber_false, vertexNumber_true, ExecutableOrderedTransitArcs.arc,
    Int.toNat_mul, Int.toNat_natCast]
  rfl

/-- Every stored arc has the exact fields of the corresponding abstract
split arc under the explicit input numbering. -/
theorem produced_arc (a : SplitArc G) (hb : ∀ u, 0 ≤ buying u) (ha : ∀ u, 0 ≤ rental u) :
    (ExecutableOrderedSplitInput.arcs M (vertexRecords M x buying rental) (dartRecords G dartOrder))[(arcNumber G dartOrder a).val]'(by
        simpa only [ExecutableOrderedSplitInput.arcs_length, vertexRecords_length, dartRecords_length]
          using (arcNumber G dartOrder a).isLt) =
      ExecutableFirstInputLayout.fromEdge
        (ExecutableFinNetworkEncoding.edgeData (network G dartOrder M x buying rental s t)
          (arcNumber G dartOrder a)) := by
  cases a with
  | inl pair =>
      rcases pair with ⟨v, side⟩
      cases side with
      | false =>
          rw [first_record G dartOrder M x buying rental s t v ha]
          have index : (arcNumber G dartOrder (.inl (v, false))).val = 2 * v.val := by
            simp only [arcNumber_resource, Fin.val_castAdd, vertexNumber_false]
          simp only [index, ExecutableOrderedSplitInput.arcs]
          rw [List.getElem_append_left (by
            rw [ExecutableOrderedResourceArcs.resourceArcs_length, vertexRecords_length]
            have bound := v.isLt
            omega)]
          rw [resource_get_even M 0 (vertexRecords M x buying rental) v.val
            (by simpa only [vertexRecords_length] using v.isLt), Nat.zero_add]
          simp only [vertexRecords, List.getElem_ofFn]
      | true =>
          rw [second_record G dartOrder M x buying rental s t v hb ha]
          have index : (arcNumber G dartOrder (.inl (v, true))).val = 2 * v.val + 1 := by
            simp only [arcNumber_resource, Fin.val_castAdd, vertexNumber_true]
          simp only [index, ExecutableOrderedSplitInput.arcs]
          rw [List.getElem_append_left (by
            rw [ExecutableOrderedResourceArcs.resourceArcs_length, vertexRecords_length]
            have bound := v.isLt
            omega)]
          rw [resource_get_odd M 0 (vertexRecords M x buying rental) v.val
            (by simpa only [vertexRecords_length] using v.isLt), Nat.zero_add]
          simp only [vertexRecords, List.getElem_ofFn]
  | inr dart =>
      rw [transit_record G dartOrder M x buying rental s t dart]
      have index : (arcNumber G dartOrder (.inr dart)).val = 2 * n + (dartOrder dart).val := by
        simp only [arcNumber_transit, Fin.val_natAdd]
      simp only [index, ExecutableOrderedSplitInput.arcs]
      rw [List.getElem_append_right (by
        rw [ExecutableOrderedResourceArcs.resourceArcs_length, vertexRecords_length]
        omega)]
      simp only [ExecutableOrderedResourceArcs.resourceArcs_length, vertexRecords_length,
        Nat.add_sub_cancel_left, List.getElem_map, dartRecords, List.getElem_ofFn]
      exact congrArg (fun edge : G.Dart => ExecutableOrderedTransitArcs.arc M (edge.fst.val, edge.snd.val))
        (dartOrder.symm_apply_apply dart)

/-- Equality of the complete produced arc list, including order and
parallel-arc identities, with the native input instance. -/
theorem arcs_eq (hb : ∀ u, 0 ≤ buying u) (ha : ∀ u, 0 ≤ rental u) :
    ExecutableOrderedSplitInput.arcs M (vertexRecords M x buying rental) (dartRecords G dartOrder) =
      (inputInstance G dartOrder M x buying rental s t).edges.map ExecutableFirstInputLayout.fromEdge := by
  apply List.ext_getElem
  · simp only [ExecutableOrderedSplitInput.arcs_length, vertexRecords_length, dartRecords_length,
      inputInstance, ExecutableFinNetworkEncoding.toInstance, List.length_map, List.length_ofFn]
  · intro i first second
    let e : Fin (2 * n + d) := ⟨i, by
      simpa only [ExecutableOrderedSplitInput.arcs_length, vertexRecords_length, dartRecords_length] using first⟩
    have entry := produced_arc G dartOrder M x buying rental s t ((arcNumber G dartOrder).symm e) hb ha
    rw [Equiv.apply_symm_apply] at entry
    simpa only [inputInstance, ExecutableFinNetworkEncoding.toInstance,
      List.getElem_map, List.getElem_ofFn] using entry

/-- The physical writer supplies exactly the original-graph input consumed
by the checked perturbed-input builder and the residual-graph builder. -/
theorem graph_words (hb : ∀ u, 0 ≤ buying u) (ha : ∀ u, 0 ≤ rental u) :
    ExecutableOrderedSplitInput.graphWords M (vertexRecords M x buying rental) (dartRecords G dartOrder) =
      ExecutableFirstRecordBuilder.inputWords
        (canonicalModel G dartOrder M x buying rental s t).toInstance.n
        (ExecutableFirstInputLayout.originalArcs (canonicalModel G dartOrder M x buying rental s t)) := by
  unfold ExecutableOrderedSplitInput.graphWords ExecutableFirstRecordBuilder.inputWords
    ExecutableFirstInputLayout.originalArcs
  erw [canonical_input]
  simp only [input_vertexCount, vertexRecords_length, arcs_eq G dartOrder M x buying rental s t hb ha]

/-- Pulling a vertex through the semantic model preserves its actual
stored split-vertex number. -/
theorem encoded_vertex (v : SplitVertex (Fin n)) :
    ((canonicalModel G dartOrder M x buying rental s t).vertexEquiv
      ((canonicalIso G dartOrder M x buying rental s t).vertex v)).val = (vertexNumber n v).val :=
  ExecutableInstanceModel.vertexOrder_symm_encoded _ _

/-- The transported first result uses the corresponding cell in the one
actual compact arc array. -/
theorem encoded_arc (a : SplitArc G) :
    ((canonicalModel G dartOrder M x buying rental s t).arcEquiv
      ((canonicalIso G dartOrder M x buying rental s t).arc a)).val = (arcNumber G dartOrder a).val := by
  change (ExecutableInstanceModel.arcOrder (inputInstance G dartOrder M x buying rental s t)
    ((ExecutableInstanceModel.arcOrder (inputInstance G dartOrder M x buying rental s t)).symm
      (ExecutableFinNetworkEncoding.arcEquiv (network G dartOrder M x buying rental s t)
        (arcNumber G dartOrder a)))).val = (arcNumber G dartOrder a).val
  exact congrArg Fin.val ((ExecutableInstanceModel.arcOrder
    (inputInstance G dartOrder M x buying rental s t)).apply_symm_apply _)

theorem request_demands (v : Fin (inputInstance G dartOrder M x buying rental s t).n) :
    (canonicalModel G dartOrder M x buying rental s t).demand v =
      if v = (canonicalIso G dartOrder M x buying rental s t).vertex (s, false) then (M : ℤ)
      else if v = (canonicalIso G dartOrder M x buying rental s t).vertex (t, true) then -(M : ℤ)
      else 0 := by
  obtain ⟨⟨u, side⟩, rfl⟩ := (canonicalIso G dartOrder M x buying rental s t).vertex.surjective v
  rw [(canonicalIso G dartOrder M x buying rental s t).demand]
  simp only [Equiv.apply_eq_iff_eq]
  cases side <;> simp [splitNetwork, splitDemand] <;> split_ifs <;> simp_all

/-- The first perturbation writer, with the physical source and sink
numbers, produces precisely the canonical records for the actual first
MCF call. -/
theorem perturbed_record_words (hM : 0 < M) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    ExecutableInputLayout.records (ExecutableInputLayout.instanceTokens
      ((canonicalModel G dartOrder M x buying rental s t).perturbed (2 * M)).toInstance) =
      ExecutableFirstRecordBuilder.recordWords (2 * n) (2 * s.val) (2 * t.val + 1) M (2 * M)
        (ExecutableOrderedSplitInput.arcs M (vertexRecords M x buying rental) (dartRecords G dartOrder)) := by
  let iso := canonicalIso G dartOrder M x buying rental s t
  have zeroLower : ∀ a, (canonicalModel G dartOrder M x buying rental s t).lower a = 0 := by
    intro a
    obtain ⟨original, rfl⟩ := iso.arc.surjective a
    rw [iso.lower]
    rfl
  have upperNonneg : ∀ a, 0 ≤ (canonicalModel G dartOrder M x buying rental s t).upper a := by
    intro a
    obtain ⟨original, rfl⟩ := iso.arc.surjective a
    rw [iso.upper]
    exact (splitCapacity_bounds_for_perturbation G hM x grid cap original).1
  have fields := ExecutableFirstInputLayout.record_words
    (canonicalModel G dartOrder M x buying rental s t) (2 * M) M
    (iso.vertex (s, false)) (iso.vertex (t, true)) zeroLower upperNonneg
    (by
      intro v
      convert request_demands G dartOrder M x buying rental s t v using 1
      dsimp only [iso]
      split_ifs <;> rfl)
  dsimp only [iso] at fields
  erw [encoded_vertex, encoded_vertex] at fields
  simp only [vertexNumber_false, vertexNumber_true, ExecutableFirstInputLayout.originalArcs] at fields
  erw [canonical_input] at fields
  simpa only [input_vertexCount, ← arcs_eq G dartOrder M x buying rental s t hb ha] using fields

end BuyAtBulkTight.Solver.ExecutableOrderedSplitLayout

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedSplitLayout.graph_words
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedSplitLayout.perturbed_record_words
