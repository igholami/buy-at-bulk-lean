import BuyAtBulkTight.Tariff.LayerUniversal
import BuyAtBulkTight.Marginal.RoutingLists

/-! Applying the proved marginal-list algorithm to the actual layer LP. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.LayerCloning
open BuyAtBulkTight.Rounding BuyAtBulkTight.Marginal
open scoped BigOperators

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)} {Q : Fin h → Type}
  (f : FinitePathLP G (Fin h) Q)

def fiberEquiv : Sigma (Fiber (V := V) (T := T) h) ≃
    (V × ThroughputLayers.Copy h) ⊕ T where
  toFun a := match a with
    | ⟨.inl v,j⟩ => .inl (v,j)
    | ⟨.inr t,_⟩ => .inr t
  invFun a := match a with
    | .inl (v,j) => ⟨.inl v,j⟩
    | .inr t => ⟨.inr t,PUnit.unit⟩
  left_inv := by rintro ⟨v | t,j⟩; rfl; cases j; rfl
  right_inv := by rintro (⟨v,j⟩ | t) <;> rfl

theorem fiber_card : Fintype.card (Sigma (Fiber (V := V) (T := T) h)) =
    Fintype.card V * (h + 1) + Fintype.card T := by
  rw [Fintype.card_congr (fiberEquiv (V := V) (T := T) (h := h))]
  simp [ThroughputLayers.Copy]

def ordinaryCopies : Finset (Sigma (Fiber (V := V) (T := T) h)) :=
  Finset.univ.filter (fun a => ∃ v : V, a.1 = Sum.inl v)

theorem ordinary_copy_mem (v : V) (j : ThroughputLayers.Copy h) :
    Sigma.mk (Sum.inl v) j ∈ ordinaryCopies (T := T) (h := h) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v,rfl⟩⟩

variable (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)
  (private_source : ∀ i, ∃ t, f.source i = Sum.inr t)
  (private_target : ∀ i, ∃ t, f.target i = Sum.inr t)

theorem source_not_ordinary (i : Fin h) :
    (layerLP f demand hd private_source private_target).source i ∉ ordinaryCopies := by
  intro member
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp member).2
  obtain ⟨t,ht⟩ := private_source i
  change f.source i = Sum.inl v at hv
  rw [ht] at hv
  contradiction

theorem target_not_ordinary (i : Fin h) :
    (layerLP f demand hd private_source private_target).target i ∉ ordinaryCopies := by
  intro member
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp member).2
  obtain ⟨t,ht⟩ := private_target i
  change f.target i = Sum.inl v at hv
  rw [ht] at hv
  contradiction

theorem traffic_event_le_buy {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {P : Fin h → Type} {lp : FinitePathLP H (Fin h) P} (out : IntegralOutput lp)
    (demand : Fin h → ℝ) (w : W) :
    (if 0 < traffic out demand w then (1 : ℝ) else 0) ≤ buyIndicator out w := by
  classical
  by_cases used : ∃ i, w ∈ (out.path i).val.support
  · obtain ⟨i,hi⟩ := used
    have bought := out.supported i w hi
    simp only [buyIndicator, ite_eq_left bought]
    split_ifs <;> norm_num
  · have none : ∀ i, w ∉ (out.path i).val.support := by simpa using used
    have zero : traffic out demand w = 0 := by simp [traffic, pathIndicator, none]
    simpa only [zero, lt_self_iff_false, ite_false] using buyIndicator_nonneg out w

theorem copyTraffic_eq_traffic {Ω : Type*} (outputs : Ω → IntegralOutput
    (layerLP f demand hd private_source private_target)) (v : V) (j : ThroughputLayers.Copy h) (ω : Ω) :
    copyTraffic f demand (fun ω => (outputs ω).path) v j ω =
      traffic (outputs ω) demand ⟨Sum.inl v,j⟩ := by
  simp only [copyTraffic, rawLoad, traffic, pathIndicator, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Sigma.mk (Sum.inl v) j ∈ ((outputs ω).path i).val.support <;> simp only [hi, ite_true, ite_false]

include private_source private_target in
/-- The universal list is now constructed by the actual new rounder;
there is no pricing-oracle or marginal-certificate hypothesis. -/
theorem layer_marginal_family (hh : 0 < h) :
    ∃ (n : ℕ) (hn : 0 < n) (routes : Fin n → Routing f),
      n ≤ 4*1024^2*(1024+1)*(2*(Fintype.card V*(h+1)+Fintype.card T))^2 ∧
      (∀ v j, (uniformLaw n hn).positive (copyTraffic f demand routes v j) ≤
        (69 * roundingHeight h) * (layers f demand hd v).copyWidth j) ∧
      (∀ v j, (uniformLaw n hn).expect (copyTraffic f demand routes v j) ≤
        ((69 * roundingHeight h) * (layers f demand hd v).copyWidth j) *
          (layers f demand hd v).copyLoad j) := by
  classical
  let lp := layerLP f demand hd private_source private_target
  obtain ⟨outputs, nonempty, size, supported, marginal⟩ := objective_routing_list lp hh ordinaryCopies
    (source_not_ordinary f demand hd private_source private_target)
    (target_not_ordinary f demand hd private_source private_target) demand hd
  have hn : 0 < outputs.length := List.length_pos_iff.mpr nonempty
  let routes : Fin outputs.length → Routing f := fun ω => (outputs.get ω).path
  refine ⟨outputs.length, hn, routes, ?_, ?_, ?_⟩
  · simpa only [fiber_card] using size
  · intro v j
    have bound := (marginal ⟨Sum.inl v,j⟩ (ordinary_copy_mem v j)).1
    calc
      _ = (uniformLaw outputs.length hn).expect
          (fun ω => if 0 < traffic (outputs.get ω) demand ⟨Sum.inl v,j⟩ then 1 else 0) := by
        unfold FiniteLaw.positive FiniteLaw.expect
        apply Finset.sum_congr rfl
        intro ω _
        rw [copyTraffic_eq_traffic f demand hd private_source private_target outputs.get v j ω]
        by_cases hx : 0 < traffic (outputs.get ω) demand ⟨Sum.inl v,j⟩ <;>
          simp only [hx, ite_true, ite_false, mul_one, mul_zero]
      _ ≤ (uniformLaw outputs.length hn).expect (fun ω => buyIndicator (outputs.get ω) ⟨Sum.inl v,j⟩) :=
        FiniteLaw.expect_mono _ (fun ω => traffic_event_le_buy (outputs.get ω) demand ⟨Sum.inl v,j⟩)
      _ = listMean outputs (fun out => buyIndicator out ⟨Sum.inl v,j⟩) := by
        simpa only [listMean] using uniformLaw_expect outputs hn (fun out => buyIndicator out ⟨Sum.inl v,j⟩)
      _ ≤ _ := bound
  · intro v j
    have bound := (marginal ⟨Sum.inl v,j⟩ (ordinary_copy_mem v j)).2
    have eqload : fractionalTraffic lp demand ⟨Sum.inl v,j⟩ =
        (layers f demand hd v).copyWidth j * (layers f demand hd v).copyLoad j :=
      layerLP_fractional_load f demand hd private_source private_target v j
    rw [eqload] at bound
    calc
      _ = (uniformLaw outputs.length hn).expect (fun ω => traffic (outputs.get ω) demand ⟨Sum.inl v,j⟩) := by
        congr 1
        funext ω
        exact copyTraffic_eq_traffic f demand hd private_source private_target outputs.get v j ω
      _ = listMean outputs (fun out => traffic out demand ⟨Sum.inl v,j⟩) := by
        simpa only [listMean] using uniformLaw_expect outputs hn (fun out => traffic out demand ⟨Sum.inl v,j⟩)
      _ ≤ _ := by simpa only [mul_assoc] using bound

end BuyAtBulkTight.Tariff.LayerCloning
