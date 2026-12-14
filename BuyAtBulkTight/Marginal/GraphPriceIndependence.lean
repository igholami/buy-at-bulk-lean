import BuyAtBulkTight.Marginal.GraphLists

/-!
# Original-graph marginal lists fixed before prices

Price erasure takes place on `GraphData` before the node subdivision or
any choice of a routing list.  Consequently even the subdivision's
dependent vertex and path types are fixed before the irrelevant prices
are supplied.  Restoring prices copies the original path codes, and
therefore the decoded original simple paths, unchanged.

These are mathematical selections and their exact repricing identities.
No executable construction or running-time claim is made in this file.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Marginal
open BuyAtBulk BuyAtBulkTight.Rounding BuyAtBulkTight.Rounding.GraphBridge GraphResources

namespace GraphPrices

/-- Change only the two original resource-price functions. -/
def reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) : GraphData :=
  { D with buying := b, length := l, buying_nonneg := hb, length_nonneg := hl }

theorem requestCount_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) :
    (reprice D b l hb hl).requestCount = D.requestCount := rfl

theorem demand_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) (i : Fin D.requestCount) :
    (reprice D b l hb hl).demand i = D.demand i := rfl

theorem length_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) (a : Fin D.resourceCount) :
    (reprice D b l hb hl).length a = l a := rfl

theorem decode_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (p : Fin D.toInstance.pathCount) :
    (reprice D b l hb hl).decode p = D.decode p := rfl

theorem pathResources_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) (p : D.TaggedPath) :
    (reprice D b l hb hl).pathResources p = D.pathResources p := by
  classical
  ext a
  simp only [GraphData.pathResources, reprice, Finset.mem_filter, Finset.mem_univ, true_and]
  cases D.location a <;> rfl

/-- The original fractional coordinates are unchanged by repricing. -/
def fractional (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (f : D.toInstance.FractionalSolution) :
    (reprice D b l hb hl).toInstance.FractionalSolution where
  opening := f.opening
  flow := f.flow

theorem fractional_opening (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (f : D.toInstance.FractionalSolution) (a : Fin D.resourceCount) :
    (fractional D b l hb hl f).opening a = f.opening a := rfl

theorem uses_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (p : Fin D.toInstance.pathCount) :
    (reprice D b l hb hl).toInstance.uses p = D.toInstance.uses p := by
  change (reprice D b l hb hl).pathResources ((reprice D b l hb hl).decode p) = _
  rw [pathResources_reprice, decode_reprice]

theorem resourceFlow_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (f : D.toInstance.FractionalSolution) (i : Fin D.requestCount)
    (a : Fin D.resourceCount) :
    (reprice D b l hb hl).toInstance.resourceFlow (fractional D b l hb hl f) i a =
      D.toInstance.resourceFlow f i a := by
  simp only [Instance.resourceFlow, pathResources_reprice, decode_reprice, fractional]
  rfl

theorem feasible (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :
    (reprice D b l hb hl).toInstance.Feasible (fractional D b l hb hl f) := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩
  intro i a
  simpa only [resourceFlow_reprice, fractional_opening] using hf.2.2.2.2 i a

/-- Restore the original graph input while retaining every original path code. -/
def restoreRouting (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (routing : (reprice D b l hb hl).toInstance.IntegralRouting) :
    D.toInstance.IntegralRouting where
  path := routing.path
  allowed_path := routing.allowed_path

theorem restoreRouting_usedResources (D : GraphData)
    (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (routing : (reprice D b l hb hl).toInstance.IntegralRouting) :
    D.toInstance.usedResources (restoreRouting D b l hb hl routing) =
      (reprice D b l hb hl).toInstance.usedResources routing := by
  simp only [Instance.usedResources, pathResources_reprice, decode_reprice, restoreRouting]
  rfl

/-- Price transport preserves the actual decoded original simple path. -/
theorem restoreRouting_decode (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (routing : (reprice D b l hb hl).toInstance.IntegralRouting)
    (i : Fin D.requestCount) :
    D.decode ((restoreRouting D b l hb hl routing).path i) =
      (reprice D b l hb hl).decode (routing.path i) := rfl

theorem restoreRouting_sourceSupported (D : GraphData)
    (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (f : D.toInstance.FractionalSolution)
    (routing : (reprice D b l hb hl).toInstance.IntegralRouting) :
    OriginalSourceSupported D f (restoreRouting D b l hb hl routing) ↔
      OriginalSourceSupported (reprice D b l hb hl) (fractional D b l hb hl f) routing :=
  Iff.rfl

theorem restoreRouting_buyingEvent (D : GraphData)
    (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (routing : (reprice D b l hb hl).toInstance.IntegralRouting)
    (a : Fin D.resourceCount) :
    buyingEvent D (restoreRouting D b l hb hl routing) a =
      buyingEvent (reprice D b l hb hl) routing a := by
  simp only [buyingEvent, restoreRouting_usedResources]

theorem restoreRouting_routedLoad (D : GraphData)
    (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (routing : (reprice D b l hb hl).toInstance.IntegralRouting)
    (a : Fin D.resourceCount) :
    routedLoad D (restoreRouting D b l hb hl routing) a =
      routedLoad (reprice D b l hb hl) routing a := by
  simp only [routedLoad, pathResources_reprice, decode_reprice, restoreRouting, demand_reprice]
  rfl

theorem fractionalLoad_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a)
    (f : D.toInstance.FractionalSolution) (a : Fin D.resourceCount) :
    fractionalLoad (reprice D b l hb hl) (fractional D b l hb hl f) a =
      fractionalLoad D f a := by
  simp only [fractionalLoad, resourceFlow_reprice, demand_reprice]
  rfl

theorem pathLength_repriceBuying (D : GraphData) (b : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (p : Fin D.toInstance.pathCount) :
    (reprice D b D.length hb D.length_nonneg).toInstance.pathLength p =
      D.toInstance.pathLength p := by
  simp only [Instance.pathLength, pathResources_reprice, decode_reprice, length_reprice]
  rfl

theorem fractionalLength_repriceBuying (D : GraphData) (b : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (f : D.toInstance.FractionalSolution)
    (i : Fin D.requestCount) :
    (reprice D b D.length hb D.length_nonneg).toInstance.fractionalLength
      (fractional D b D.length hb D.length_nonneg f) i =
      D.toInstance.fractionalLength f i := by
  simp only [Instance.fractionalLength, pathLength_repriceBuying, fractional]
  rfl

/-- The subdivision types need not be equal; their cardinalities are equal
by the constructor-preserving equivalence. -/
def subdivisionEquiv (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) :
    NodeReduction.Vertex (reprice D b l hb hl) ≃ NodeReduction.Vertex D where
  toFun := fun v => match v with
    | .original v => .original v
    | .edge e => .edge e
    | .leaf i side => .leaf i side
  invFun := fun v => match v with
    | .original v => .original v
    | .edge e => .edge e
    | .leaf i side => .leaf i side
  left_inv := by intro v; cases v <;> rfl
  right_inv := by intro v; cases v <;> rfl

theorem subdivision_card (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) :
    Fintype.card (NodeReduction.Vertex (reprice D b l hb hl)) =
      Fintype.card (NodeReduction.Vertex D) :=
  Fintype.card_congr (subdivisionEquiv D b l hb hl)

def erase (D : GraphData) : GraphData :=
  reprice D (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)

def eraseBuying (D : GraphData) : GraphData :=
  reprice D (fun _ => 0) D.length (fun _ => le_rfl) D.length_nonneg

theorem erase_reprice (D : GraphData) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) :
    erase (reprice D b l hb hl) = erase D := rfl

theorem eraseBuying_reprice (D : GraphData) (b : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) :
    eraseBuying (reprice D b D.length hb D.length_nonneg) = eraseBuying D := rfl

end GraphPrices

/-- An original-graph routing list chosen after erasing both original price
functions, before subdivision and all list selection. -/
def independentGraphObjectiveList (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    List D.toInstance.IntegralRouting :=
  (Classical.choose (natural_lp_objective_marginals (GraphPrices.erase D)
    (GraphPrices.fractional D (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) f)
    (GraphPrices.feasible D (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) f hf)
    hh)).map
      (GraphPrices.restoreRouting D (fun _ => 0) (fun _ => 0)
        (fun _ => le_rfl) (fun _ => le_rfl))

theorem independentGraphObjectiveList_spec (D : GraphData)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (hh : 0 < D.requestCount) :
    let outputs := independentGraphObjectiveList D f hf hh
    outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*(2*Fintype.card (NodeReduction.Vertex D))^2 ∧
      (∀ routing ∈ outputs, OriginalSourceSupported D f routing) ∧
      ∀ a : Fin D.resourceCount,
        listMean outputs (fun routing => buyingEvent D routing a) ≤
          69*roundingHeight D.requestCount*(f.opening a : ℝ) ∧
        listMean outputs (fun routing => routedLoad D routing a) ≤
          69*roundingHeight D.requestCount*fractionalLoad D f a := by
  dsimp only [independentGraphObjectiveList]
  obtain ⟨hne, hsize, hsupport, hmean⟩ := Classical.choose_spec
    (natural_lp_objective_marginals (GraphPrices.erase D)
      (GraphPrices.fractional D (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) f)
      (GraphPrices.feasible D (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) f hf) hh)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hne
  · simpa only [List.length_map, GraphPrices.erase, GraphPrices.subdivision_card] using hsize
  · intro routing member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact hsupport original originalMember
  · intro a
    rw [listMean_map, listMean_map]
    simpa only [GraphPrices.restoreRouting_buyingEvent, GraphPrices.restoreRouting_routedLoad,
      GraphPrices.erase, GraphPrices.fractionalLoad_reprice, GraphPrices.requestCount_reprice,
      GraphPrices.fractional_opening] using hmean a

/-- Repricing the original graph preserves the whole selected list, including
every original simple path, list position, and repetition. -/
theorem independentGraphObjectiveList_reprice (D : GraphData)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (hh : 0 < D.requestCount) (b l : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) (hl : ∀ a, 0 ≤ l a) :
    (independentGraphObjectiveList (GraphPrices.reprice D b l hb hl)
      (GraphPrices.fractional D b l hb hl f) (GraphPrices.feasible D b l hb hl f hf) hh).map
        (GraphPrices.restoreRouting D b l hb hl) =
      independentGraphObjectiveList D f hf hh := by
  simp only [independentGraphObjectiveList, List.map_map]
  rfl

/-- With prescribed lengths, erase only original buying prices before the
subdivision and selection. -/
def independentGraphPrescribedList (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    List D.toInstance.IntegralRouting :=
  (Classical.choose (natural_lp_prescribed_marginals (GraphPrices.eraseBuying D)
    (GraphPrices.fractional D (fun _ => 0) D.length (fun _ => le_rfl) D.length_nonneg f)
    (GraphPrices.feasible D (fun _ => 0) D.length (fun _ => le_rfl) D.length_nonneg f hf)
    hh)).map
      (GraphPrices.restoreRouting D (fun _ => 0) D.length (fun _ => le_rfl) D.length_nonneg)

theorem independentGraphPrescribedList_spec (D : GraphData)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (hh : 0 < D.requestCount) :
    let outputs := independentGraphPrescribedList D f hf hh
    outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*(Fintype.card (NodeReduction.Vertex D))^2 ∧
      (∀ routing ∈ outputs, OriginalSourceSupported D f routing ∧
        ∀ i, (D.toInstance.pathLength (routing.path i) : ℝ) ≤
          121*roundingHeight D.requestCount*D.toInstance.fractionalLength f i) ∧
      ∀ a : Fin D.resourceCount,
        listMean outputs (fun routing => buyingEvent D routing a) ≤
          121*roundingHeight D.requestCount*(f.opening a : ℝ) := by
  dsimp only [independentGraphPrescribedList]
  obtain ⟨hne, hsize, hsupport, hmean⟩ := Classical.choose_spec
    (natural_lp_prescribed_marginals (GraphPrices.eraseBuying D)
      (GraphPrices.fractional D (fun _ => 0) D.length (fun _ => le_rfl) D.length_nonneg f)
      (GraphPrices.feasible D (fun _ => 0) D.length (fun _ => le_rfl) D.length_nonneg f hf) hh)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hne
  · simpa only [List.length_map, GraphPrices.eraseBuying, GraphPrices.subdivision_card] using hsize
  · intro routing member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    refine ⟨(hsupport original originalMember).1, ?_⟩
    intro i
    change (D.toInstance.pathLength (original.path i) : ℝ) ≤ _
    simpa only [GraphPrices.eraseBuying, GraphPrices.pathLength_repriceBuying,
      GraphPrices.fractionalLength_repriceBuying, GraphPrices.requestCount_reprice]
      using (hsupport original originalMember).2 i
  · intro a
    rw [listMean_map]
    simpa only [GraphPrices.restoreRouting_buyingEvent, GraphPrices.eraseBuying,
      GraphPrices.requestCount_reprice, GraphPrices.fractional_opening] using hmean a

/-- With prescribed lengths fixed, original buying prices have no effect on
the selected original-graph list. -/
theorem independentGraphPrescribedList_reprice (D : GraphData)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (hh : 0 < D.requestCount) (b : Fin D.resourceCount → ℚ)
    (hb : ∀ a, 0 ≤ b a) :
    (independentGraphPrescribedList (GraphPrices.reprice D b D.length hb D.length_nonneg)
      (GraphPrices.fractional D b D.length hb D.length_nonneg f)
      (GraphPrices.feasible D b D.length hb D.length_nonneg f hf) hh).map
        (GraphPrices.restoreRouting D b D.length hb D.length_nonneg) =
      independentGraphPrescribedList D f hf hh := by
  simp only [independentGraphPrescribedList, List.map_map]
  rfl

#print axioms independentGraphObjectiveList_spec
#print axioms independentGraphObjectiveList_reprice
#print axioms independentGraphPrescribedList_spec
#print axioms independentGraphPrescribedList_reprice
#print axioms GraphPrices.restoreRouting_decode

end BuyAtBulkTight.Marginal
