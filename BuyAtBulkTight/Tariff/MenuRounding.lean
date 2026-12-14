import BuyAtBulkTight.Tariff.MenuProjection

/-! The actual finite-menu rounding theorem at the unrounded constant. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.MenuRounding
open BuyAtBulkTight.Rounding LayerCloning
open scoped BigOperators

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)} {Q : Fin h → Type}

/-- For every feasible fractional path routing, one actual integral
routing costs at most `68.4 H` times its finite-menu layer payment. -/
theorem menu_routing_exists (f : FinitePathLP G (Fin h) Q) (hh : 0 < h)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i) (menu : V → IndexedMenu)
    (private_source : ∀ i, ∃ t, f.source i = Sum.inr t)
    (private_target : ∀ i, ∃ t, f.target i = Sum.inr t) :
    ∃ route : ∀ i, G.Path (f.source i) (f.target i),
      (∑ v : V, (menu v).value (originalTraffic f demand route v)) ≤
        (342/5 : ℝ) * roundingHeight h * ∑ v : V, (layers f demand hd v).payment (menu v).value := by
  obtain ⟨out,_,cost,_⟩ := supported_objective_rounding_all
    (pricedLP f demand hd menu private_source private_target) hh demand (fun i => (hd i).le)
  rw [priced_budget] at cost
  exact ⟨projectRouting f out.path,
    (projected_total_cost_le f demand hd menu private_source private_target out).trans cost⟩

#print axioms menu_routing_exists
end BuyAtBulkTight.Tariff.MenuRounding
