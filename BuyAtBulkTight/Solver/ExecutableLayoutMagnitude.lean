import BuyAtBulkTight.Solver.ExecutableFirstCanonicalInput
import BuyAtBulkTight.Solver.ExecutableRecoveryRecordBuilder

set_option autoImplicit false

/-!
# Magnitudes of the actual record fields and canonical limb base

These elementary bounds apply to the values in the arrays written by the
input builders, including tags, signs, endpoints, capacities, costs and
demands. The canonical limb base is at most twice the input bit length; no
exponential bound in that bit length is used.
-/

namespace BuyAtBulkTight.Solver.ExecutableLayoutMagnitude

open MinCostFlow MinCostFlow.Scaling ExecutableInputLayout ExecutableNetworkBounds

theorem token_value_le (I : Instance) (valid : I.IsValid) (capacity cost demand : ℕ)
    (bounded : DataBounds I capacity cost demand) (token : Token) (member : token ∈ instanceTokens I) :
    token.value.natAbs ≤ I.n + I.m + capacity + cost + demand + 1 := by
  simp only [instanceTokens, List.mem_append] at member
  rcases member with (header | edgeField) | vertexField
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at header
    rcases header with rfl | rfl <;> simp only [Token.value, Int.natAbs_natCast] <;> omega
  · obtain ⟨edge, edgeMember, field⟩ := List.mem_flatMap.mp edgeField
    have endpoints := valid.1 edge edgeMember
    have values := bounded.1 edge edgeMember
    simp only [edgeTokens, List.mem_cons, List.not_mem_nil, or_false] at field
    rcases field with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Token.value, Int.natAbs_natCast] <;> omega
  · obtain ⟨z, zMember, rfl⟩ := List.mem_map.mp vertexField
    have value := bounded.2 z zMember
    change z.natAbs ≤ _
    omega

theorem limb_base_le (I : Instance) : 2 ^ I.limbWidth ≤ 2 * I.bitLength := by
  rw [Instance.limbWidth, pow_succ]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt (ExecutableCanonicalInput.bitLength_pos I)))

theorem limb_width_le (I : Instance) : I.limbWidth ≤ I.bitLength + 1 := by
  exact Nat.add_le_add_right (Nat.log_le_self 2 I.bitLength) 1

theorem circulation_words_le (J : Circulation) (capacity cost : ℕ)
    (capacities : ∀ e, J.capacity e ≤ capacity) (costs : J.CostsBounded cost)
    (value : ℕ) (member : value ∈ J.solverWords) :
    value ≤ J.n + J.m + capacity + cost + 1 := by
  simp only [Circulation.solverWords, List.mem_cons] at member
  rcases member with rfl | rfl | edgeField
  · omega
  · omega
  · obtain ⟨e, _, field⟩ := List.mem_flatMap.mp edgeField
    have tail := (J.tail e).isLt
    have head := (J.head e).isLt
    have capacityBound := capacities e
    have costBound := costs e
    simp only [Circulation.solverEdgeWords, List.mem_cons, List.not_mem_nil, or_false] at field
    rcases field with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · split_ifs <;> omega
    · exact costBound.trans (by omega)

noncomputable section

theorem original_words_le {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)
    (capacity cost : ℕ) (capacities : ∀ a, (N.upper a).natAbs ≤ capacity)
    (costs : ∀ a, (N.cost a).natAbs ≤ cost) (value : ℕ)
    (member : value ∈ ExecutableFirstRecordBuilder.inputWords N.toInstance.n
      (ExecutableFirstInputLayout.originalArcs N)) :
    value ≤ N.toInstance.n + N.toInstance.m + capacity + cost + 1 := by
  simp only [ExecutableFirstRecordBuilder.inputWords, List.mem_cons] at member
  rcases member with rfl | rfl | edgeField
  · omega
  · rw [ExecutableFirstInputLayout.originalArcs_length]
    omega
  · obtain ⟨arc, arcMember, field⟩ := List.mem_flatMap.mp edgeField
    change arc ∈ N.toInstance.edges.map ExecutableFirstInputLayout.fromEdge at arcMember
    obtain ⟨edge, edgeMember, rfl⟩ := List.mem_map.mp arcMember
    have endpoints := N.toInstance_valid.1 edge edgeMember
    have fieldValues : edge.upper.natAbs ≤ capacity ∧ edge.cost.natAbs ≤ cost := by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp edgeMember
      exact ⟨capacities _, costs _⟩
    have upperNat : edge.upper.toNat ≤ capacity := by omega
    simp only [ExecutableGraphRecords.ArcRecord.words, ExecutableEdgeRecords.edgeWords,
      ExecutableFirstInputLayout.fromEdge, List.mem_cons, List.not_mem_nil, or_false] at field
    rcases field with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · change (if edge.cost < 0 then 1 else 0) ≤ _
      split_ifs <;> omega
    · omega

end

end BuyAtBulkTight.Solver.ExecutableLayoutMagnitude

#print axioms BuyAtBulkTight.Solver.ExecutableLayoutMagnitude.token_value_le
#print axioms BuyAtBulkTight.Solver.ExecutableLayoutMagnitude.original_words_le
