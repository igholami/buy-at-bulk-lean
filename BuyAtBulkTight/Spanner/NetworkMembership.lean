import BuyAtBulkTight.Spanner.NetworkSupport

set_option autoImplicit false

/-! # Provenance of every selected concrete link -/

namespace BuyAtBulkTight.Spanner
universe u v w

namespace SweepState
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n} {threshold : ℝ}

theorem step_purchases_property (pred : Link → Prop)
    (shortcut : ∀ plan origin current before, pred (plans.shortcut plan origin current before))
    (state : SweepState links plans threshold Label) (cluster : Fin n)
    (old : ∀ purchase ∈ state.purchases, pred purchase.2) :
    ∀ purchase ∈ (state.step cluster).purchases, pred purchase.2 := by
  classical
  cases found : state.pending cluster with
  | nil => simpa [step, found] using old
  | cons head tail =>
    let packet := PlannedArrival.merge (incomingFamily head tail)
    have chosen : pred packet.chosenLink := shortcut packet.plan packet.origin packet.current packet.before
    simp only [step, found]
    split_ifs <;> intro purchase member <;> rcases List.mem_cons.mp member with equal | member
    · subst purchase; exact chosen
    · exact old purchase member
    · subst purchase; exact chosen
    · exact old purchase member

theorem run_purchases_property (pred : Link → Prop)
    (shortcut : ∀ plan origin current before, pred (plans.shortcut plan origin current before))
    (initial : SweepState links plans threshold Label)
    (old : ∀ purchase ∈ initial.purchases, pred purchase.2) (k : ℕ) :
    ∀ purchase ∈ (initial.run k).purchases, pred purchase.2 := by
  induction k with
  | zero => exact old
  | succ k ih =>
      simp only [run]
      split_ifs
      · exact step_purchases_property pred shortcut _ _ ih
      · exact ih

end SweepState

namespace LayerNetwork
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) {threshold : ℝ}

theorem bought_property (pred : Link → Prop)
    (shortcut : ∀ depth plan origin current before,
      pred ((network.layer depth).plans.shortcut plan origin current before)) (fuel depth : ℕ) :
    ∀ link ∈ network.bought (threshold := threshold) fuel depth, pred link := by
  classical
  induction fuel generalizing depth with
  | zero => simp [bought]
  | succ fuel ih =>
      intro link member
      rcases Finset.mem_union.mp member with earlier | current
      · exact ih (depth + 1) link earlier
      · rcases List.mem_map.mp (List.mem_toFinset.mp current) with ⟨purchase, present, rfl⟩
        exact SweepState.run_purchases_property pred (shortcut depth) _
          (by simp [LayerSweep.initial]) _ purchase present

theorem preselected_property (pred : Link → Prop)
    (exits : ∀ depth link, link ∈ (network.layer depth).preselected → pred link) (fuel depth : ℕ) :
    ∀ link ∈ network.preselected fuel depth, pred link := by
  classical
  induction fuel generalizing depth with
  | zero => simp [preselected]
  | succ fuel ih =>
      intro link member
      rcases Finset.mem_union.mp member with current | earlier
      · exact exits depth link current
      · exact ih (depth + 1) link earlier

theorem selected_property (pred : Link → Prop)
    (shortcut : ∀ depth plan origin current before,
      pred ((network.layer depth).plans.shortcut plan origin current before))
    (exits : ∀ depth link, link ∈ (network.layer depth).preselected → pred link) (fuel depth : ℕ) :
    ∀ link ∈ network.selected (threshold := threshold) fuel depth, pred link := by
  classical
  intro link member
  rcases Finset.mem_union.mp member with exit | bought
  · exact network.preselected_property pred exits fuel depth link exit
  · exact network.bought_property pred shortcut fuel depth link bought

end LayerNetwork
end BuyAtBulkTight.Spanner
