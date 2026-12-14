import BuyAtBulkTight.LowerBound.GraphSize

/-!
# Every physical edge represented in the dyadic lower-bound graph

The original cost model omits the free stub-to-root edges. Before the positive
perturbation in Corollary 14, these must become explicit resources too. This
constructor adds exactly those edges at zero buying and rental cost.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.EdgeGap
open BuyAtBulk
open scoped BigOperators

abbrev FullResource (m u : ℕ) := Resource m u ⊕ (Request m × Choice u)

def fullResourceEdge {m u : ℕ} : FullResource m u → Sym2 (Vertex m u)
  | .inl a => resourceEdge a
  | .inr (i, c) => s(Vertex.stub i c, Vertex.root)

theorem fullResourceEdge_injective {m u : ℕ} :
    Function.Injective (@fullResourceEdge m u) := by
  intro a b equal
  rcases a with a | ⟨i, c⟩ <;> rcases b with b | ⟨j, d⟩
  · exact congrArg Sum.inl (resourceEdge_injective equal)
  · cases a <;> simp [fullResourceEdge, resourceEdge, paidLeft, paidRight,
      midVertex, leftVertex, Sym2.eq_iff] at equal
  · cases b <;> simp [fullResourceEdge, resourceEdge, paidLeft, paidRight,
      midVertex, leftVertex, Sym2.eq_iff] at equal
  · simpa [fullResourceEdge, Sym2.eq_iff] using equal

theorem fullResourceEdge_valid {m u : ℕ} (a : FullResource m u) :
    fullResourceEdge a ∈ (graph m u).edgeSet := by
  rcases a with a | ⟨i, c⟩
  · exact resourceEdge_valid a
  · exact stub_root_adj i c

theorem fullResourceEdge_complete {m u : ℕ} (e : Sym2 (Vertex m u))
    (belongs : e ∈ (graph m u).edgeSet) :
    ∃ a : FullResource m u, fullResourceEdge a = e := by
  induction e using Sym2.inductionOn with
  | hf v w =>
    rcases adjacency_cases v w belongs with ⟨a, same⟩ | ⟨i, c, same⟩
    · exact ⟨.inl a, same⟩
    · exact ⟨.inr (i, c), same⟩

def fullResourceCode (m u : ℕ) : FullResource m u ≃ Fin (Fintype.card (FullResource m u)) :=
  Fintype.equivFin _

abbrev completeGraphData (m u q : ℕ) (hq : 0 < q) : GraphData where
  Vertex := Vertex m u
  vertexFintype := inferInstance
  graph := graph m u
  resourceCount := Fintype.card (FullResource m u)
  requestCount := Fintype.card (Request m)
  source := fun i => .source ((requestCode m).symm i)
  target := fun _ => .root
  location := fun a => .inr (fullResourceEdge ((fullResourceCode m u).symm a))
  location_injective := by
    intro a b equal
    exact (fullResourceCode m u).symm.injective
      (fullResourceEdge_injective (Sum.inr.inj equal))
  location_valid := fun a => fullResourceEdge_valid ((fullResourceCode m u).symm a)
  buying := fun a => match (fullResourceCode m u).symm a with
    | .inl a => buying a
    | .inr _ => 0
  length := fun a => match (fullResourceCode m u).symm a with
    | .inl a => length q a
    | .inr _ => 0
  demand := fun i => demand q ((requestCode m).symm i)
  buying_nonneg := by
    intro a
    rcases (fullResourceCode m u).symm a with a | a
    · exact buying_nonneg a
    · exact le_rfl
  length_nonneg := by
    intro a
    rcases (fullResourceCode m u).symm a with a | a
    · exact length_nonneg q a
    · exact le_rfl
  demand_pos := fun i => demand_pos hq ((requestCode m).symm i)

def completedOldResource {m u : ℕ} (a : Fin (Fintype.card (Resource m u))) :
    Fin (Fintype.card (FullResource m u)) :=
  fullResourceCode m u (.inl ((resourceCode m u).symm a))

def completedFreeResource {m u : ℕ} (ic : Request m × Choice u) :
    Fin (Fintype.card (FullResource m u)) := fullResourceCode m u (.inr ic)

theorem completedOldResource_injective {m u : ℕ} :
    Function.Injective (@completedOldResource m u) :=
  (fullResourceCode m u).injective.comp (Sum.inl_injective.comp (resourceCode m u).symm.injective)

theorem completeGraphData_decode (m u q : ℕ) (hq : 0 < q)
    (p : Fin (graphData m u q hq).toInstance.pathCount) :
    (completeGraphData m u q hq).decode p = (graphData m u q hq).decode p := rfl

private theorem graphData_uses_iff (D : GraphData) (p : Fin D.toInstance.pathCount)
    (a : Fin D.resourceCount) :
    a ∈ D.toInstance.uses p ↔ match D.location a with
      | .inl v => v ∈ (D.decode p).2.val.support
      | .inr e => e ∈ (D.decode p).2.val.edges := by
  classical
  cases located : D.location a <;>
    simp [GraphData.toInstance, GraphData.pathResources, located]

theorem completedOldResource_uses (m u q : ℕ) (hq : 0 < q)
    (p : Fin (graphData m u q hq).toInstance.pathCount)
    (a : Fin (Fintype.card (Resource m u))) :
    completedOldResource a ∈ (completeGraphData m u q hq).toInstance.uses p ↔
      a ∈ (graphData m u q hq).toInstance.uses p := by
  classical
  rw [graphData_uses_iff, graphData_uses_iff]
  simp only [completeGraphData, graphData, completedOldResource,
    Equiv.symm_apply_apply, fullResourceEdge]
  rfl

theorem completedResource_cases {m u : ℕ} (a : Fin (Fintype.card (FullResource m u))) :
    (∃ b, completedOldResource b = a) ∨ (∃ ic, completedFreeResource ic = a) := by
  obtain ⟨b, rfl⟩ := (fullResourceCode m u).surjective a
  rcases b with b | ic
  · exact Or.inl ⟨resourceCode m u b, by simp [completedOldResource]⟩
  · exact Or.inr ⟨ic, rfl⟩

@[simp] theorem completedOldResource_buying (m u q : ℕ) (hq : 0 < q)
    (a : Fin (Fintype.card (Resource m u))) :
    (completeGraphData m u q hq).buying (completedOldResource a) =
      (graphData m u q hq).buying a := by
  simp [completeGraphData, completedOldResource, graphData]

@[simp] theorem completedOldResource_length (m u q : ℕ) (hq : 0 < q)
    (a : Fin (Fintype.card (Resource m u))) :
    (completeGraphData m u q hq).length (completedOldResource a) =
      (graphData m u q hq).length a := by
  simp [completeGraphData, completedOldResource, graphData]

@[simp] theorem completedFreeResource_buying (m u q : ℕ) (hq : 0 < q)
    (ic : Request m × Choice u) :
    (completeGraphData m u q hq).buying (completedFreeResource ic) = 0 := by
  simp [completeGraphData, completedFreeResource]

@[simp] theorem completedFreeResource_length (m u q : ℕ) (hq : 0 < q)
    (ic : Request m × Choice u) :
    (completeGraphData m u q hq).length (completedFreeResource ic) = 0 := by
  simp [completeGraphData, completedFreeResource]

theorem sum_completedResources {m u : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin (Fintype.card (FullResource m u)) → A) :
    (∑ a, f a) = (∑ a, f (completedOldResource a)) +
      ∑ ic : Request m × Choice u, f (completedFreeResource ic) := by
  rw [← (fullResourceCode m u).sum_comp f, Fintype.sum_sum_type]
  congr 1
  rw [← (resourceCode m u).symm.sum_comp]
  rfl

theorem completeGraphData_scope (m u q : ℕ) (hq : 0 < q) :
    (∀ a, ∃ e, (completeGraphData m u q hq).location a = .inr e) ∧
      (∀ e ∈ (graph m u).edgeSet,
        ∃ a, (completeGraphData m u q hq).location a = .inr e) := by
  refine ⟨fun a => ⟨_, rfl⟩, ?_⟩
  intro e belongs
  obtain ⟨a, same⟩ := fullResourceEdge_complete e belongs
  refine ⟨fullResourceCode m u a, ?_⟩
  simp only [completeGraphData, Equiv.symm_apply_apply, same]

theorem completeGraphData_resourceCount (m u q : ℕ) (hq : 0 < q) :
    (completeGraphData m u q hq).resourceCount =
      pathSize m u + 3 * ((2 ^ m - 1) * 2 ^ u) := by
  change Fintype.card (FullResource m u) = _
  simp only [FullResource, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    resource_count, request_count]
  ring

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.completeGraphData_scope
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.completedOldResource_uses
