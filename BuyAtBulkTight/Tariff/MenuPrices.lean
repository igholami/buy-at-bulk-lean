import BuyAtBulkTight.Tariff.LayerMarginals
import BuyAtBulkTight.Tariff.QueryMenus

/-! Affine prices attaining the tariff at every throughput layer. -/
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

def option (v : V) : ThroughputLayers.Copy h → Fin (menu v).count
  | none => ⟨0,(menu v).positive⟩
  | some j => Classical.choose ((menu v).menu.value_attained
      (ne_of_gt ((layers f demand hd v).load_pos j.isLt)))

theorem option_attains (v : V) (j : Fin h) :
    (menu v).value ((layers f demand hd v).load j.val) =
      (menu v).menu.line (option f demand hd menu v (some j)) ((layers f demand hd v).load j.val) :=
  Classical.choose_spec ((menu v).menu.value_attained (ne_of_gt ((layers f demand hd v).load_pos j.isLt)))

def buying : Sigma (Fiber (V := V) (T := T) h) → ℝ
  | ⟨.inl v,j⟩ => (menu v).menu.buying (option f demand hd menu v j)
  | ⟨.inr _,_⟩ => 0

def rental : Sigma (Fiber (V := V) (T := T) h) → ℝ
  | ⟨.inl v,j⟩ => (menu v).menu.rental (option f demand hd menu v j)
  | ⟨.inr _,_⟩ => 0

theorem buying_nonneg (x : Sigma (Fiber (V := V) (T := T) h)) : 0 ≤ buying f demand hd menu x := by
  rcases x with ⟨v | t,j⟩
  · exact (menu v).menu.buying_nonneg _
  · exact le_rfl

theorem rental_nonneg (x : Sigma (Fiber (V := V) (T := T) h)) : 0 ≤ rental f demand hd menu x := by
  rcases x with ⟨v | t,j⟩
  · exact (menu v).menu.rental_nonneg _
  · exact le_rfl

theorem copy_payment (v : V) (j : ThroughputLayers.Copy h) :
    buying f demand hd menu ⟨.inl v,j⟩ * (layers f demand hd v).copyWidth j +
      rental f demand hd menu ⟨.inl v,j⟩ *
        ((layers f demand hd v).copyWidth j * (layers f demand hd v).copyLoad j) =
      (layers f demand hd v).copyWidth j * (menu v).value ((layers f demand hd v).copyLoad j) := by
  cases j with
  | none => simp [ThroughputLayers.copyWidth,ThroughputLayers.copyLoad]
  | some j =>
      change _ * (layers f demand hd v).width j.val + _ *
        ((layers f demand hd v).width j.val * (layers f demand hd v).load j.val) =
        (layers f demand hd v).width j.val * (menu v).value ((layers f demand hd v).load j.val)
      rw [option_attains]
      unfold FiniteMenu.line buying rental
      ring

theorem sum_copies (g : Sigma (Fiber (V := V) (T := T) h) → ℝ)
    (zero : ∀ t, g ⟨Sum.inr t,PUnit.unit⟩ = 0) :
    (∑ x, g x) = ∑ v : V, ∑ j : ThroughputLayers.Copy h, g ⟨Sum.inl v,j⟩ := by
  rw [← Equiv.sum_comp (fiberEquiv (V := V) (T := T) (h := h)).symm g]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,fiberEquiv,Equiv.coe_fn_symm_mk,zero,
    Finset.sum_const_zero,add_zero]

end BuyAtBulkTight.Tariff.MenuRounding
