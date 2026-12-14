import BuyAtBulkTight.Rounding.LiftRouting

/-! The purchased vertex set underlying the lifted request paths. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily
open scoped BigOperators
variable {V C : Type} [DecidableEq V] [Fintype C] {G : SimpleGraph V}
variable {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}

namespace RoutingLift
variable
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (rounded : Fin count → ℝ)
    (L : ConcreteLinks (G := G) (roundedRequestFamily data rounded)
      representative buying length price allowance)
    (R : (roundedRequestFamily data rounded).RequestRouting (requestLeft data) (requestRight data))

def centerNodes : Finset V := Finset.univ.image representative

def bottomNodes : Finset V := Finset.univ.biUnion fun t : Fin count =>
  ((data t).sourceArm ⟨0, Nat.zero_lt_succ _⟩).support.toFinset ∪
    ((data t).targetArm ⟨0, Nat.zero_lt_succ _⟩).support.toFinset

def linkNodes : Finset V := R.selected.biUnion fun e => (L.walk e).support.toFinset

def network : Finset V := centerNodes (representative := representative) ∪
  (bottomNodes data ∪ linkNodes data rounded L R)

theorem center_mem_network (c : C) : representative c ∈ network data rounded L R := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)

theorem sourceArm_supported (t : Fin count) :
    WalkSupported (network data rounded L R) ((data t).sourceArm ⟨0, Nat.zero_lt_succ _⟩) := by
  intro v hv
  apply Finset.mem_union_right
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_union_left _
    (List.mem_toFinset.mpr hv)⟩

theorem targetArm_supported (t : Fin count) :
    WalkSupported (network data rounded L R) ((data t).targetArm ⟨0, Nat.zero_lt_succ _⟩) := by
  intro v hv
  apply Finset.mem_union_right
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_union_right _
    (List.mem_toFinset.mpr hv)⟩

theorem link_supported (e : (roundedRequestFamily data rounded).Link) (he : e ∈ R.selected) :
    WalkSupported (network data rounded L R) (L.walk e) := by
  intro v hv
  apply Finset.mem_union_right
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr hv⟩

theorem centerWalk_supported (t : Fin count) :
    WalkSupported (network data rounded L R) (centerWalk data rounded L R t) := by
  unfold centerWalk
  apply WalkSupported.copy
  exact realize_supported representative R.selected (fun e _ => L.walk e)
    (network data rounded L R) (center_mem_network data rounded L R)
    (link_supported data rounded L R) (R.route t) (R.supported t)

theorem walk_supported (t : Fin count) :
    WalkSupported (network data rounded L R) (walk data rounded L R t) :=
  (sourceArm_supported data rounded L R t).append
    ((centerWalk_supported data rounded L R t).append
      (targetArm_supported data rounded L R t).reverse)

theorem path_supported (t : Fin count) :
    WalkSupported (network data rounded L R) (path data rounded L R t).val :=
  (walk_supported data rounded L R t).toPath

theorem centerNodes_price (hfreeb : ∀ c, buying (representative c) = 0) :
    (∑ v ∈ centerNodes (representative := representative), buying v) = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
  exact hfreeb c

theorem bottomNodes_price (hb : ∀ v, 0 ≤ buying v) :
    (∑ v ∈ bottomNodes data, buying v) ≤ 4 * count * base := by
  apply (biUnion_price_le buying hb Finset.univ _).trans
  calc
    (∑ t : Fin count, ∑ v ∈
        ((data t).sourceArm ⟨0, Nat.zero_lt_succ _⟩).support.toFinset ∪
          ((data t).targetArm ⟨0, Nat.zero_lt_succ _⟩).support.toFinset, buying v) ≤
        ∑ _t : Fin count, 4 * base := by
      apply Finset.sum_le_sum
      intro t _
      have hunion := union_price_le buying hb
        ((data t).sourceArm ⟨0, Nat.zero_lt_succ _⟩).support.toFinset
        ((data t).targetArm ⟨0, Nat.zero_lt_succ _⟩).support.toFinset
      have hleft := support_price_le_walkCost buying hb ((data t).sourceArm ⟨0, Nat.zero_lt_succ _⟩)
      have hright := support_price_le_walkCost buying hb ((data t).targetArm ⟨0, Nat.zero_lt_succ _⟩)
      have hbl := (data t).sourceArm_buying ⟨0, Nat.zero_lt_succ _⟩
      have hbr := (data t).targetArm_buying ⟨0, Nat.zero_lt_succ _⟩
      simp only [buyingLevel, pow_zero, mul_one] at hbl hbr
      linarith
    _ = 4 * count * base := by simp; ring

theorem linkNodes_price (hb : ∀ v, 0 ≤ buying v) :
    (∑ v ∈ linkNodes data rounded L R, buying v) ≤ R.buying price := by
  apply (biUnion_price_le buying hb R.selected _).trans
  apply Finset.sum_le_sum
  intro e _
  exact (support_price_le_walkCost buying hb (L.walk e)).trans (L.buying_bound e)

/-- Repeated use of a selected link contributes only once to buying cost. -/
theorem network_price (hb : ∀ v, 0 ≤ buying v)
    (hfreeb : ∀ c, buying (representative c) = 0) :
    (∑ v ∈ network data rounded L R, buying v) ≤ 4 * count * base + R.buying price := by
  have houter := union_price_le buying hb (centerNodes (representative := representative))
    (bottomNodes data ∪ linkNodes data rounded L R)
  have hinner := union_price_le buying hb (bottomNodes data) (linkNodes data rounded L R)
  have hcenters := centerNodes_price (representative := representative) hfreeb
  have hbottom := bottomNodes_price data hb
  have hlinks := linkNodes_price data rounded L R hb
  change (∑ v ∈ network data rounded L R, buying v) ≤ _ at houter
  linarith

theorem network_price_of_certificate (gamma : ℝ)
    (certificate : (roundedRequestFamily data rounded).PathSpannerCertificate
      price allowance L.linkLength gamma (requestLeft data) (requestRight data))
    (hb : ∀ v, 0 ≤ buying v) (hfreeb : ∀ c, buying (representative c) = 0) :
    (∑ v ∈ network data rounded L certificate.toRequestRouting, buying v) ≤
      4 * count * base + (1 + 2 * gamma) * ∑ c, price c :=
  (network_price data rounded L certificate.toRequestRouting hb hfreeb).trans
    (add_le_add le_rfl certificate.buying_bound)

end RoutingLift
end BuyAtBulkTight.Rounding
