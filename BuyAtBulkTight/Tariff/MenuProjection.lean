import BuyAtBulkTight.Tariff.MenuLP
import BuyAtBulkTight.Tariff.UniversalRoutings

/-! Actual projected tariff cost is bounded by the affine output cost. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.MenuRounding
open BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal LayerCloning
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)} {Q : Fin h → Type}
  (f : FinitePathLP G (Fin h) Q) (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)
  (menu : V → IndexedMenu)
  (private_source : ∀ i, ∃ t, f.source i = Sum.inr t)
  (private_target : ∀ i, ∃ t, f.target i = Sum.inr t)
  (out : IntegralOutput (pricedLP f demand hd menu private_source private_target))

theorem raw_traffic (v : V) (j : ThroughputLayers.Copy h) :
    rawLoad G (Fiber h) (copySource f) (copyTarget f) out.path demand (.inl v) j =
      traffic out demand ⟨.inl v,j⟩ := by
  simp only [rawLoad,traffic,pathIndicator,mul_ite,mul_one,mul_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Sigma.mk (Sum.inl v) j ∈ (out.path i).val.support <;>
    simp only [hi,ite_true,ite_false]

theorem copy_cost_le (v : V) (j : ThroughputLayers.Copy h) :
    (menu v).value (traffic out demand ⟨.inl v,j⟩) ≤
      buying f demand hd menu ⟨.inl v,j⟩ * buyIndicator out ⟨.inl v,j⟩ +
        rental f demand hd menu ⟨.inl v,j⟩ * traffic out demand ⟨.inl v,j⟩ := by
  have hn := traffic_nonneg out demand (fun i => (hd i).le) ⟨Sum.inl v,j⟩
  by_cases hz : traffic out demand ⟨Sum.inl v,j⟩ = 0
  · simp only [hz,IndexedMenu.value,FiniteMenu.value_zero,mul_zero,add_zero]
    exact mul_nonneg (buying_nonneg f demand hd menu _) (buyIndicator_nonneg out _)
  · have hp : 0 < traffic out demand ⟨Sum.inl v,j⟩ := lt_of_le_of_ne hn (Ne.symm hz)
    have hb := traffic_event_le_buy out demand ⟨Sum.inl v,j⟩
    simp only [ite_eq_left hp] at hb
    calc
      _ ≤ (menu v).menu.line (option f demand hd menu v j)
          (traffic out demand ⟨Sum.inl v,j⟩) :=
        (menu v).menu.value_le_line _ hn
      _ = buying f demand hd menu ⟨Sum.inl v,j⟩ +
          rental f demand hd menu ⟨Sum.inl v,j⟩ * traffic out demand ⟨Sum.inl v,j⟩ := rfl
      _ ≤ _ := add_le_add (by
        have h := mul_le_mul_of_nonneg_left hb (buying_nonneg f demand hd menu ⟨Sum.inl v,j⟩)
        simpa only [mul_one] using h) le_rfl

theorem projected_resource_cost_le (v : V) :
    (menu v).value (originalTraffic f demand (projectRouting f out.path) v) ≤
      ∑ j : ThroughputLayers.Copy h,
        (buying f demand hd menu ⟨.inl v,j⟩ * buyIndicator out ⟨.inl v,j⟩ +
          rental f demand hd menu ⟨.inl v,j⟩ * traffic out demand ⟨.inl v,j⟩) := by
  have projection := projection_cost_le G (Fiber h) (copySource f) (copyTarget f) out.path demand
    anchor (fun i => (hd i).le) (Sum.inl v) (menu v).menu.value_zero
    ((menu v).menu.monotone _) (concave_subadditive ((menu v).menu.concave _) (menu v).menu.value_zero)
  change (menu v).value (originalTraffic f demand (projectRouting f out.path) v) ≤
    ∑ j, (menu v).value (rawLoad G (Fiber h) (copySource f) (copyTarget f) out.path demand (.inl v) j) at projection
  simp_rw [raw_traffic f demand hd menu private_source private_target out] at projection
  exact projection.trans (Finset.sum_le_sum (fun j _ => copy_cost_le f demand hd menu private_source private_target out v j))

theorem projected_total_cost_le :
    (∑ v : V, (menu v).value (originalTraffic f demand (projectRouting f out.path) v)) ≤
      out.objective demand := by
  calc
    _ ≤ ∑ v : V, ∑ j : ThroughputLayers.Copy h,
        (buying f demand hd menu ⟨.inl v,j⟩ * buyIndicator out ⟨.inl v,j⟩ +
          rental f demand hd menu ⟨.inl v,j⟩ * traffic out demand ⟨.inl v,j⟩) :=
      Finset.sum_le_sum (fun v _ => projected_resource_cost_le f demand hd menu private_source private_target out v)
    _ = ∑ x, (buying f demand hd menu x * buyIndicator out x +
        rental f demand hd menu x * traffic out demand x) :=
      (sum_copies (V := V) (T := T) (h := h)
        (fun x => buying f demand hd menu x * buyIndicator out x +
          rental f demand hd menu x * traffic out demand x)
        (by intro t; simp [buying,rental])).symm
    _ = out.objective demand := by
      rw [Finset.sum_add_distrib]
      change (∑ x, (pricedLP f demand hd menu private_source private_target).buying x * buyIndicator out x) +
        (∑ x, (pricedLP f demand hd menu private_source private_target).length x * traffic out demand x) = _
      rw [buying_identity,rental_identity]
      rfl

end BuyAtBulkTight.Tariff.MenuRounding
