import BuyAtBulkTight.Tradeoff.BatchForward

set_option autoImplicit false

namespace BuyAtBulkTight.Tradeoff
open Spanner
universe u v w

namespace BatchForward
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n}
  {threshold : ℝ} {cluster : Fin n}

theorem queue_all_update {Index : Type*} [DecidableEq Index] {Item : Index → Type*}
    (pred : ∀ index, Item index → Prop) (items : ∀ index, List (Item index))
    (index : Index) (new : List (Item index))
    (old_good : ∀ i, ∀ item ∈ items i, pred i item)
    (new_good : ∀ item ∈ new, pred index item) :
    ∀ i, ∀ item ∈ Function.update items index new i, pred i item := by
  intro i item member
  by_cases same : i = index
  · subst i
    exact new_good item (by simpa using member)
  · exact old_good i item (by simpa [Function.update_of_ne same] using member)

theorem forward_all
    (pendingPred : ∀ cluster, PlannedArrival links plans threshold Label cluster → Prop)
    (finishedPred : ExitedPacket links plans threshold Label → Prop)
    (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster)
    (good : state.All pendingPred finishedPred)
    (advance_good : ∀ next, pendingPred _ (packet.advance next))
    (exit_good : ∀ last, finishedPred ⟨packet.plan, packet.exit last⟩) :
    (forward state packet).All pendingPred finishedPred := by
  classical
  by_cases next : packet.current.val+1 < plans.length packet.plan+1
  · have pending_good := queue_all_update pendingPred state.pending
      (plans.step packet.plan ⟨packet.current.val+1,next⟩)
      (packet.advance next :: state.pending _) good.1 (by
        intro incoming member
        rcases List.mem_cons.mp member with equal | member
        · subst incoming; exact advance_good next
        · exact good.1 _ incoming member)
    simpa [forward, next, SweepState.All] using And.intro pending_good good.2
  · have finished_good : ∀ incoming ∈
        (⟨packet.plan,packet.exit next⟩ :: state.finished), finishedPred incoming := by
      intro incoming member
      rcases List.mem_cons.mp member with equal | member
      · subst incoming; exact exit_good next
      · exact good.2 incoming member
    simpa [forward, next, SweepState.All] using And.intro good.1 finished_good

theorem forwardAll_all
    (pendingPred : ∀ cluster, PlannedArrival links plans threshold Label cluster → Prop)
    (finishedPred : ExitedPacket links plans threshold Label → Prop)
    (state : SweepState links plans threshold Label)
    (packets : List (PacketOnPlan links plans threshold Label cluster))
    (good : state.All pendingPred finishedPred)
    (advance_good : ∀ packet ∈ packets, ∀ next, pendingPred _ (packet.advance next))
    (exit_good : ∀ packet ∈ packets, ∀ last, finishedPred ⟨packet.plan,packet.exit last⟩) :
    (forwardAll state packets).All pendingPred finishedPred := by
  induction packets generalizing state with
  | nil => exact good
  | cons packet rest ih =>
    apply ih (forward state packet)
    · exact forward_all pendingPred finishedPred state packet good
        (advance_good packet (List.mem_cons_self ..)) (exit_good packet (List.mem_cons_self ..))
    · intro other member
      exact advance_good other (List.mem_cons_of_mem packet member)
    · intro other member
      exact exit_good other (List.mem_cons_of_mem packet member)

theorem forward_usesOnly (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster)
    (base : Finset Link) (exits : plans.preselected ⊆ base)
    (supported : state.UsesOnly base)
    (packet_supported : packet.packet.UsesOnly (state.selected base)) :
    (forward state packet).UsesOnly base := by
  classical
  let larger := insert packet.chosenLink (state.selected base)
  have subset : state.selected base ⊆ larger := Finset.subset_insert _ _
  have old_pending : ∀ i, ∀ incoming ∈ state.pending i, incoming.UsesOnly larger :=
    fun i incoming member => incoming.usesOnly_mono (supported.1 i incoming member) subset
  have old_finished : ∀ incoming ∈ state.finished, incoming.2.UsesOnly larger :=
    fun incoming member => incoming.2.usesOnly_mono (supported.2 incoming member) subset
  have packet_new : packet.packet.UsesOnly larger := packet.packet.usesOnly_mono packet_supported subset
  have bought : packet.chosenLink ∈ larger := Finset.mem_insert_self _ _
  have exits_new : plans.preselected ⊆ larger :=
    exits.trans (Finset.subset_union_left.trans subset)
  by_cases next : packet.current.val+1 < plans.length packet.plan+1
  · have arrival := packet.advance_usesOnly next larger packet_new bought
    have pending_support := queue_all_update (fun _ incoming => incoming.UsesOnly larger)
      state.pending (plans.step packet.plan ⟨packet.current.val+1,next⟩)
      (packet.advance next :: state.pending _) old_pending (by
        intro incoming member
        rcases List.mem_cons.mp member with equal | member
        · subst incoming; exact arrival
        · exact old_pending _ incoming member)
    simpa [forward, next, SweepState.UsesOnly, SweepState.selected, Finset.union_insert, larger]
      using And.intro pending_support old_finished
  · have arrival := packet.exit_usesOnly next larger packet_new bought exits_new
    have finished_support : ∀ incoming ∈ (⟨packet.plan,packet.exit next⟩ :: state.finished),
        incoming.2.UsesOnly larger := by
      intro incoming member
      rcases List.mem_cons.mp member with equal | member
      · subst incoming; exact arrival
      · exact old_finished incoming member
    simpa [forward, next, SweepState.UsesOnly, SweepState.selected, Finset.union_insert, larger]
      using And.intro old_pending finished_support

theorem forwardAll_usesOnly (state : SweepState links plans threshold Label)
    (packets : List (PacketOnPlan links plans threshold Label cluster))
    (base : Finset Link) (exits : plans.preselected ⊆ base)
    (supported : state.UsesOnly base)
    (packets_supported : ∀ packet ∈ packets, packet.packet.UsesOnly (state.selected base)) :
    (forwardAll state packets).UsesOnly base := by
  induction packets generalizing state with
  | nil => exact supported
  | cons packet rest ih =>
    apply ih (forward state packet)
    · exact forward_usesOnly state packet base exits supported
        (packets_supported packet (List.mem_cons_self ..))
    · intro other member
      exact other.packet.usesOnly_mono
        (packets_supported other (List.mem_cons_of_mem packet member))
        (forward_selected_mono state packet base)

theorem forward_purchases (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster) :
    (forward state packet).purchases = (cluster,packet.chosenLink) :: state.purchases := by
  classical
  unfold forward
  split_ifs <;> rfl

theorem forward_purchase_property (P : Link → Prop)
    (state : SweepState links plans threshold Label)
    (packet : PacketOnPlan links plans threshold Label cluster)
    (old : ∀ purchase ∈ state.purchases, P purchase.2) (new : P packet.chosenLink) :
    ∀ purchase ∈ (forward state packet).purchases, P purchase.2 := by
  intro purchase member
  rw [forward_purchases] at member
  rcases List.mem_cons.mp member with equal | member
  · subst purchase; exact new
  · exact old purchase member

theorem forwardAll_purchase_property (P : Link → Prop)
    (state : SweepState links plans threshold Label)
    (packets : List (PacketOnPlan links plans threshold Label cluster))
    (old : ∀ purchase ∈ state.purchases, P purchase.2)
    (new : ∀ packet ∈ packets, P packet.chosenLink) :
    ∀ purchase ∈ (forwardAll state packets).purchases, P purchase.2 := by
  induction packets generalizing state with
  | nil => exact old
  | cons packet rest ih =>
    exact ih (forward state packet)
      (forward_purchase_property P state packet old (new packet (List.mem_cons_self ..)))
      (fun other member => new other (List.mem_cons_of_mem packet member))

end BatchForward
end BuyAtBulkTight.Tradeoff
