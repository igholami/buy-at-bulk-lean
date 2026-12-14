import BuyAtBulkTight.LowerBound.IntegralCharge

/-! Transfer the graph charging theorem to the exact complete-path LP model. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
open BuyAtBulk

/-- Every integral LP routing has actual simple graph paths, with exactly the
same edge resources. -/
theorem routing_paths (m u q : ℕ) (hq : 0 < q)
    (routing : (graphData m u q hq).toInstance.IntegralRouting) :
    ∃ route : ∀ i : Request m, (graph m u).Path (.source i) .root,
      ∀ i a, resourceEdge a ∈ (route i).val.edges ↔
        resourceCode m u a ∈ (graphData m u q hq).toInstance.uses (routing.path (requestCode m i)) := by
  classical
  let D := graphData m u q hq
  have hindex : ∀ j : Fin (Fintype.card (Request m)),
      ∃ p : (graph m u).Path (.source ((requestCode m).symm j)) .root,
        ∀ a : Resource m u, resourceEdge a ∈ p.val.edges ↔
          resourceCode m u a ∈ D.toInstance.uses (routing.path j) := by
    intro j
    obtain ⟨walk, hsimple, huses⟩ := D.realization.path_sound j (routing.path j) (routing.allowed_path j)
    refine ⟨⟨walk, SimpleGraph.Walk.IsPath.mk' hsimple⟩, ?_⟩
    intro a
    rw [huses]
    change resourceEdge a ∈ walk.edges ↔ resourceCode m u a ∈ D.toInstance.walkResources D.location walk
    simp [Instance.walkResources, D, graphData] <;> rfl
  choose p hp using hindex
  have htyped : ∀ i : Request m, ∃ pt : (graph m u).Path (.source i) .root,
      ∀ a, resourceEdge a ∈ pt.val.edges ↔
        resourceCode m u a ∈ D.toInstance.uses (routing.path (requestCode m i)) := by
    intro i
    have hs : (Vertex.source ((requestCode m).symm (requestCode m i)) : Vertex m u) = Vertex.source i :=
      congrArg Vertex.source ((requestCode m).symm_apply_apply i)
    let pt : (graph m u).Path (.source i) .root :=
      ⟨(p (requestCode m i)).val.copy hs rfl,
        by simpa only [SimpleGraph.Walk.isPath_copy] using (p (requestCode m i)).property⟩
    refine ⟨pt, ?_⟩
    intro a
    change resourceEdge a ∈ ((p (requestCode m i)).val.copy hs rfl).edges ↔ _
    rw [SimpleGraph.Walk.edges_copy]
    exact hp (requestCode m i) a
  choose route hroute using htyped
  exact ⟨route, hroute⟩

/-- Reindex a path's resource-length sum by the explicit edge-resource type. -/
theorem pathLength_reindex (m u q : ℕ) (hq : 0 < q)
    (p : Fin (graphData m u q hq).toInstance.pathCount) :
    (graphData m u q hq).toInstance.pathLength p =
      ∑ a : Resource m u, if resourceCode m u a ∈ (graphData m u q hq).toInstance.uses p
        then length q a else 0 := by
  classical
  let I := (graphData m u q hq).toInstance
  calc
    I.pathLength p = ∑ a : Fin I.resourceCount, if a ∈ I.uses p then I.length a else 0 := by
      simp [Instance.pathLength]
    _ = _ := by
      have h := (resourceCode m u).symm.sum_comp
        (fun a : Resource m u => if resourceCode m u a ∈ I.uses p then length q a else 0)
      simpa only [Equiv.apply_symm_apply] using h

noncomputable def paidPurchased (m u q : ℕ) (hq : 0 < q)
    (routing : (graphData m u q hq).toInstance.IntegralRouting) : Finset (Fin (pathSize m u)) :=
  Finset.univ.filter fun x => resourceCode m u (.paid x) ∈
    (graphData m u q hq).toInstance.usedResources routing

/-- Buying cost is exactly the number of purchased edges on the distinguished
path; every connector is free to buy. -/
theorem integralBuyingCost_eq (m u q : ℕ) (hq : 0 < q)
    (routing : (graphData m u q hq).toInstance.IntegralRouting) :
    (graphData m u q hq).toInstance.integralBuyingCost routing =
      ((paidPurchased m u q hq routing).card : ℚ) := by
  classical
  let I := (graphData m u q hq).toInstance
  calc
    I.integralBuyingCost routing =
        ∑ a : Fin I.resourceCount, if a ∈ I.usedResources routing then I.buying a else 0 := by
      simp [Instance.integralBuyingCost]
    _ = ∑ a : Resource m u, if resourceCode m u a ∈ I.usedResources routing then buying a else 0 := by
      have h := (resourceCode m u).symm.sum_comp
        (fun a : Resource m u => if resourceCode m u a ∈ I.usedResources routing then buying a else 0)
      simpa only [Equiv.apply_symm_apply] using h
    _ = ∑ x : Fin (pathSize m u),
        if resourceCode m u (.paid x) ∈ I.usedResources routing then (1 : ℚ) else 0 := by
      rw [sum_resources]
      simp [buying]
    _ = _ := by
      rw [← Finset.sum_filter]
      change (∑ _x ∈ paidPurchased m u q hq routing, (1 : ℚ)) = _
      simp

/-- The exact lower-bound charge for every integral routing of the natural
LP, with no restriction on the available simple paths. -/
theorem integral_charge (m u q : ℕ) (hq : 2 ≤ q)
    (routing : (graphData m u q (by omega)).toInstance.IntegralRouting) :
    (2 : ℚ) ^ u * m * (2 : ℚ) ^ m ≤
      (4 * (2 : ℚ) ^ u + m) * (graphData m u q (by omega)).toInstance.integralBuyingCost routing +
      (2 * (2 : ℚ) ^ u) * (graphData m u q (by omega)).toInstance.integralRentalCost routing := by
  classical
  have hqp : 0 < q := by omega
  let D := graphData m u q hqp
  let I := D.toInstance
  obtain ⟨route, hroute⟩ := routing_paths m u q hqp routing
  let P := paidPurchased m u q hqp routing
  let B := P.image Fin.val
  have hBcard : B.card = P.card := Finset.card_image_of_injective P Fin.val_injective
  have hpaid : ∀ i (a : Fin (pathSize m u)), resourceEdge (.paid a) ∈ (route i).val.edges → a.val ∈ B := by
    intro i a ha
    apply Finset.mem_image.mpr
    refine ⟨a, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ a, ?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨requestCode m i, Finset.mem_univ _, (hroute i (.paid a)).mp ha⟩
  have hlength : ∀ i : Request m, I.pathLength (routing.path (requestCode m i)) =
      routeLength q (route i).val := by
    intro i
    rw [pathLength_reindex]
    unfold routeLength
    apply Finset.sum_congr rfl
    intro a ha
    simp only [hroute i a]
  have hrental : I.integralRentalCost routing =
      ∑ i : Request m, demand q i * routeLength q (route i).val := by
    calc
      _ = ∑ i : Request m,
          I.demand (requestCode m i) * I.pathLength (routing.path (requestCode m i)) :=
        ((requestCode m).sum_comp
          (fun j => I.demand j * I.pathLength (routing.path j))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hlength]
        simp [I, D, graphData]
  have hc := graph_integral_charge hq route B hpaid
  rw [hBcard, ← integralBuyingCost_eq m u q hqp routing, ← hrental] at hc
  exact hc

end BuyAtBulkTight.LowerBound.EdgeGap
