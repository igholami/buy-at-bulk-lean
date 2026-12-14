import BuyAtBulkTight.LowerBound.PriorityGap

/-! An explicit scalar edge-release function identifies `ShortRoute` with the
usual priority-path deadline constraint. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def resourceLevel {m u : ℕ} : Resource m u → ℕ
  | .paid _ => 0
  | .sourceConnector i _ => i.1.val
  | .rootConnector i _ => i.1.val

def priorityRelease {m u : ℕ} (e : Sym2 (Vertex m u)) : ℕ :=
  ∑ a : Resource m u, if e = resourceEdge a then resourceLevel a else 0

@[simp] theorem priorityRelease_resource {m u : ℕ} (a : Resource m u) :
    priorityRelease (resourceEdge a) = resourceLevel a := by
  unfold priorityRelease
  have he : ∀ b : Resource m u, resourceEdge a = resourceEdge b ↔ a = b :=
    fun b => ⟨fun h => resourceEdge_injective h, congrArg resourceEdge⟩
  simp [he]

@[simp] theorem priorityRelease_stub_root {m u : ℕ} (i : Request m) (c : Choice u) :
    priorityRelease s(Vertex.stub i c, Vertex.root) = 0 := by
  unfold priorityRelease
  apply Finset.sum_eq_zero
  intro a ha
  have hne : s(Vertex.stub i c, Vertex.root) ≠ resourceEdge a := by
    cases a <;> simp [resourceEdge, paidLeft, paidRight, midVertex, leftVertex, Sym2.eq_iff]
  simp [hne]

theorem shortRoute_iff_deadline {m u : ℕ} (i : Request m) (p : SourcePath m u i) :
    ShortRoute i p ↔ ∀ e ∈ p.val.edges, priorityRelease e ≤ i.1.val := by
  constructor
  · intro hs e he
    have ha := (mem_allEdges_iff e).mpr (p.val.edges_subset_edgeSet he)
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
      rw [priorityRelease_resource]
      cases a with
      | paid x => exact Nat.zero_le _
      | sourceConnector k c => exact hs.1 k c he
      | rootConnector k c => exact hs.2 k c he
    · obtain ⟨⟨k,c⟩,_,rfl⟩ := Finset.mem_image.mp ha
      rw [priorityRelease_stub_root]
      exact Nat.zero_le _
  · intro h
    constructor
    · intro k c hc
      simpa [resourceLevel] using h (resourceEdge (.sourceConnector k c)) hc
    · intro k c hc
      simpa [resourceLevel] using h (resourceEdge (.rootConnector k c)) hc

/-- The priority gap stated directly with numerical edge release levels and
request deadlines. -/
theorem priority_deadline_gap (m : ℕ) (hm : 2 ≤ m)
    (route : ∀ i : Request m, SourcePath m (chosenExponent m) i)
    (hdeadline : ∀ i e, e ∈ (route i).val.edges → priorityRelease e ≤ i.1.val) :
    ((m : ℚ) / 20) * priorityBuying (priorityUniform m (chosenExponent m)) ≤
      priorityIntegralCost route :=
  priority_gap_comparison m hm route (fun i => (shortRoute_iff_deadline i (route i)).mpr (hdeadline i))

end
end BuyAtBulkTight.LowerBound.EdgeGap
