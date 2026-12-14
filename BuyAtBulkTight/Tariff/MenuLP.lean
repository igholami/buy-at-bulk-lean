import BuyAtBulkTight.Tariff.MenuPrices

/-! The repriced layer graph has exactly the prescribed tariff benchmark. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.MenuRounding
open BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal LayerCloning
open scoped BigOperators

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)} {Q : Fin h → Type}
  (f : FinitePathLP G (Fin h) Q) (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)
  (menu : V → IndexedMenu)
  (private_source : ∀ i, ∃ t, f.source i = Sum.inr t)
  (private_target : ∀ i, ∃ t, f.target i = Sum.inr t)

include private_source in
theorem source_buying (i : Fin h) : buying f demand hd menu (copySource f i) = 0 := by
  obtain ⟨t,ht⟩ := private_source i
  have he : copySource f i = ⟨Sum.inr t,anchor (Sum.inr t)⟩ :=
    congrArg (fun x => (⟨x,anchor x⟩ : Sigma (Fiber h))) ht
  rw [he]
  rfl

include private_target in
theorem target_buying (i : Fin h) : buying f demand hd menu (copyTarget f i) = 0 := by
  obtain ⟨t,ht⟩ := private_target i
  have he : copyTarget f i = ⟨Sum.inr t,anchor (Sum.inr t)⟩ :=
    congrArg (fun x => (⟨x,anchor x⟩ : Sigma (Fiber h))) ht
  rw [he]
  rfl

include private_source in
theorem source_rental (i : Fin h) : rental f demand hd menu (copySource f i) = 0 := by
  obtain ⟨t,ht⟩ := private_source i
  have he : copySource f i = ⟨Sum.inr t,anchor (Sum.inr t)⟩ :=
    congrArg (fun x => (⟨x,anchor x⟩ : Sigma (Fiber h))) ht
  rw [he]
  rfl

include private_target in
theorem target_rental (i : Fin h) : rental f demand hd menu (copyTarget f i) = 0 := by
  obtain ⟨t,ht⟩ := private_target i
  have he : copyTarget f i = ⟨Sum.inr t,anchor (Sum.inr t)⟩ :=
    congrArg (fun x => (⟨x,anchor x⟩ : Sigma (Fiber h))) ht
  rw [he]
  rfl

def pricedLP :=
  reprice (layerLP f demand hd private_source private_target)
    (buying f demand hd menu) (rental f demand hd menu)
    (buying_nonneg f demand hd menu) (rental_nonneg f demand hd menu)
    (source_buying f demand hd menu private_source) (target_buying f demand hd menu private_target)
    (source_rental f demand hd menu private_source) (target_rental f demand hd menu private_target)

theorem priced_fractional_load (v : V) (j : ThroughputLayers.Copy h) :
    fractionalTraffic (pricedLP f demand hd menu private_source private_target) demand ⟨.inl v,j⟩ =
      (layers f demand hd v).copyWidth j * (layers f demand hd v).copyLoad j :=
  layerLP_fractional_load f demand hd private_source private_target v j

/-- This is an equality of the actual affine graph LP objective, not a
bound supplied as an extra certificate. -/
theorem priced_budget :
    (pricedLP f demand hd menu private_source private_target).buyingBudget +
      fractionalRental (pricedLP f demand hd menu private_source private_target) demand =
      ∑ v : V, (layers f demand hd v).payment (menu v).value := by
  rw [← fractionalRental_identity]
  change (∑ x, buying f demand hd menu x * opening f demand hd x) +
    (∑ x, rental f demand hd menu x *
      fractionalTraffic (pricedLP f demand hd menu private_source private_target) demand x) = _
  rw [← Finset.sum_add_distrib]
  rw [sum_copies _ (by intro t; simp [buying,rental])]
  apply Finset.sum_congr rfl
  intro v _
  simp only [opening,priced_fractional_load,copy_payment]
  exact (layers f demand hd v).copy_payment (menu v).value

end BuyAtBulkTight.Tariff.MenuRounding
