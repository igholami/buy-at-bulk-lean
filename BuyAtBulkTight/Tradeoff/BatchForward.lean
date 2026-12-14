import BuyAtBulkTight.Spanner.SweepInvariant

set_option autoImplicit false

/-! Forwarding an actual finite batch of surviving packets. Every packet
buys its own concrete shortcut and follows its own increasing-activity plan. -/

namespace BuyAtBulkTight.Tradeoff
open Spanner
open scoped BigOperators
universe u v w z

namespace BatchForward
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n}
  {threshold : ℝ} {cluster : Fin n}

noncomputable def forward (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster) :
    SweepState links plans threshold Label := by
  classical
  exact if next : packet.current.val+1 < plans.length packet.plan+1 then
    let target := plans.step packet.plan ⟨packet.current.val+1,next⟩
    { pending := Function.update state.pending target (packet.advance next :: state.pending target)
      finished := state.finished
      purchases := (cluster,packet.chosenLink) :: state.purchases }
  else
    { pending := state.pending
      finished := ⟨packet.plan,packet.exit next⟩ :: state.finished
      purchases := (cluster,packet.chosenLink) :: state.purchases }

noncomputable def forwardAll : SweepState links plans threshold Label →
    List (PacketOnPlan links plans threshold Label cluster) → SweepState links plans threshold Label
  | state, [] => state
  | state, packet :: rest => forwardAll (forward state packet) rest

theorem forward_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster) :
    (forward state packet).measure value = value packet.packet + state.measure value := by
  classical
  unfold forward
  split_ifs with next
  · change SweepState.pendingMeasure value
        (Function.update state.pending (plans.step packet.plan ⟨packet.current.val+1,next⟩)
          (packet.advance next :: state.pending _)) +
        (state.finished.map (fun incoming => value incoming.2.packet)).sum = _
    rw [SweepState.pendingMeasure_push]
    change value packet.packet + SweepState.pendingMeasure value state.pending + _ = _
    exact add_assoc _ _ _
  · change SweepState.pendingMeasure value state.pending +
        ((⟨packet.plan,packet.exit next⟩ :: state.finished).map
          (fun incoming : ExitedPacket links plans threshold Label => value incoming.2.packet)).sum = _
    simp only [List.map_cons, List.sum_cons]
    change SweepState.pendingMeasure value state.pending + (value packet.packet + _) =
      value packet.packet + (SweepState.pendingMeasure value state.pending + _)
    exact add_left_comm _ _ _

theorem forwardAll_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (state : SweepState links plans threshold Label)
    (packets : List (PacketOnPlan links plans threshold Label cluster)) :
    (forwardAll state packets).measure value =
      (packets.map (fun packet => value packet.packet)).sum + state.measure value := by
  induction packets generalizing state with
  | nil => simp [forwardAll]
  | cons packet rest ih =>
    rw [forwardAll, ih, forward_measure]
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact congrArg (fun x => x + state.measure value) (add_comm _ _)

theorem forward_selected [DecidableEq Link] (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster) (base : Finset Link) :
    (forward state packet).selected base = insert packet.chosenLink (state.selected base) := by
  classical
  unfold forward
  split_ifs <;> ext link <;> simp [SweepState.selected, or_assoc, or_left_comm, or_comm]

theorem forward_selected_mono (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster) (base : Finset Link) :
    state.selected base ⊆ (forward state packet).selected base := by
  classical
  rw [forward_selected]
  exact Finset.subset_insert _ _

theorem forwardAll_selected_mono (state : SweepState links plans threshold Label)
    (packets : List (PacketOnPlan links plans threshold Label cluster)) (base : Finset Link) :
    state.selected base ⊆ (forwardAll state packets).selected base := by
  induction packets generalizing state with
  | nil => exact Finset.Subset.refl _
  | cons packet rest ih =>
    exact (forward_selected_mono state packet base).trans (ih (forward state packet))

theorem forward_pending_low (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster) (i : Fin n) (low : i ≤ cluster) :
    (forward state packet).pending i = state.pending i := by
  classical
  by_cases next : packet.current.val+1 < plans.length packet.plan+1
  · have different : i ≠ plans.step packet.plan ⟨packet.current.val+1,next⟩ :=
      ne_of_lt (low.trans_lt (packet.advance_later next))
    simp [forward, next, Function.update_of_ne different]
  · simp [forward, next]

theorem forwardAll_pending_low (state : SweepState links plans threshold Label)
    (packets : List (PacketOnPlan links plans threshold Label cluster)) (i : Fin n) (low : i ≤ cluster) :
    (forwardAll state packets).pending i = state.pending i := by
  induction packets generalizing state with
  | nil => rfl
  | cons packet rest ih => rw [forwardAll, ih, forward_pending_low state packet i low]

theorem forward_spent (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster) :
    (forward state packet).spent = state.spent + plans.price packet.chosenLink := by
  classical
  unfold forward
  split_ifs <;> simp [SweepState.spent, add_comm]

theorem forwardAll_spent (state : SweepState links plans threshold Label)
    (packets : List (PacketOnPlan links plans threshold Label cluster)) :
    (forwardAll state packets).spent = state.spent +
      (packets.map (fun packet => plans.price packet.chosenLink)).sum := by
  induction packets generalizing state with
  | nil => simp [forwardAll]
  | cons packet rest ih =>
    rw [forwardAll, ih, forward_spent]
    simp [add_assoc]

theorem shortcut_sum_le (packets : List (PacketOnPlan links plans threshold Label cluster)) :
    (packets.map (fun packet => plans.price packet.chosenLink)).sum ≤
      (packets.length : ℝ)*plans.activity cluster := by
  induction packets with
  | nil => simp
  | cons packet rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [packet.chosenLink_affordable]

theorem forwardAll_spent_le (state : SweepState links plans threshold Label)
    (packets : List (PacketOnPlan links plans threshold Label cluster)) :
    (forwardAll state packets).spent ≤ state.spent + (packets.length : ℝ)*plans.activity cluster := by
  rw [forwardAll_spent]
  exact add_le_add (le_refl _) (shortcut_sum_le packets)

end BatchForward
end BuyAtBulkTight.Tradeoff
