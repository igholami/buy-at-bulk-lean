import BuyAtBulkTight.Spanner.FiniteSweep
import BuyAtBulkTight.Spanner.PacketBounds
import BuyAtBulkTight.Spanner.PacketCost

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner.SweepState
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n} {threshold : ℝ}

def All (pendingPred : ∀ cluster, PlannedArrival links plans threshold Label cluster → Prop)
    (finishedPred : ExitedPacket links plans threshold Label → Prop)
    (state : SweepState links plans threshold Label) : Prop :=
  (∀ cluster, ∀ incoming ∈ state.pending cluster, pendingPred cluster incoming) ∧
  (∀ incoming ∈ state.finished, finishedPred incoming)

private theorem all_update {Index : Type*} [DecidableEq Index] {Item : Index → Type*}
    (pred : ∀ index, Item index → Prop) (items : ∀ index, List (Item index))
    (index : Index) (new : List (Item index))
    (old_good : ∀ i, ∀ item ∈ items i, pred i item)
    (new_good : ∀ item ∈ new, pred index item) :
    ∀ i, ∀ item ∈ Function.update items index new i, pred i item := by
  intro i item member
  by_cases same : i = index
  · subst i; exact new_good item (by simpa using member)
  · exact old_good i item (by simpa [Function.update_of_ne same] using member)

theorem step_all
    (pendingPred : ∀ cluster, PlannedArrival links plans threshold Label cluster → Prop)
    (finishedPred : ExitedPacket links plans threshold Label → Prop)
    (advance_good : ∀ {cluster m} (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster),
      (∀ i, pendingPred cluster (incoming i)) →
      ∀ next, pendingPred _ ((PlannedArrival.merge incoming).advance next))
    (exit_good : ∀ {cluster m} (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster),
      (∀ i, pendingPred cluster (incoming i)) →
      ∀ last, finishedPred ⟨(PlannedArrival.merge incoming).plan, (PlannedArrival.merge incoming).exit last⟩)
    (state : SweepState links plans threshold Label) (cluster : Fin n)
    (good : state.All pendingPred finishedPred) : (state.step cluster).All pendingPred finishedPred := by
  classical
  cases found : state.pending cluster with
  | nil => simpa [step, found] using good
  | cons head tail =>
    let packet := PlannedArrival.merge (incomingFamily head tail)
    let cleared := Function.update state.pending cluster []
    have incoming_good : ∀ i, pendingPred cluster (incomingFamily head tail i) :=
      fun i => good.1 cluster _ (by rw [found]; exact incomingFamily_mem head tail i)
    have cleared_good : ∀ i, ∀ incoming ∈ cleared i, pendingPred i incoming :=
      all_update pendingPred state.pending cluster [] good.1 (by simp)
    by_cases next : packet.current.val + 1 < plans.length packet.plan + 1
    · have next_good := advance_good (incomingFamily head tail) incoming_good next
      have pending_good := all_update pendingPred cleared
        (plans.step packet.plan ⟨packet.current.val + 1, next⟩)
        (packet.advance next :: cleared (plans.step packet.plan ⟨packet.current.val + 1, next⟩))
        cleared_good (by
          intro incoming member
          rcases List.mem_cons.mp member with equal | member
          · subst incoming; exact next_good
          · exact cleared_good _ incoming member)
      simpa [step, found, next, All, packet, cleared] using And.intro pending_good good.2
    · have next_good := exit_good (incomingFamily head tail) incoming_good next
      have finished_good : ∀ incoming ∈ (⟨packet.plan, packet.exit next⟩ :: state.finished),
          finishedPred incoming := by
        intro incoming member
        rcases List.mem_cons.mp member with equal | member
        · subst incoming; exact next_good
        · exact good.2 incoming member
      simpa [step, found, next, All, packet, cleared] using And.intro cleared_good finished_good

theorem run_all
    (pendingPred : ∀ cluster, PlannedArrival links plans threshold Label cluster → Prop)
    (finishedPred : ExitedPacket links plans threshold Label → Prop)
    (advance_good : ∀ {cluster m} (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster),
      (∀ i, pendingPred cluster (incoming i)) →
      ∀ next, pendingPred _ ((PlannedArrival.merge incoming).advance next))
    (exit_good : ∀ {cluster m} (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster),
      (∀ i, pendingPred cluster (incoming i)) →
      ∀ last, finishedPred ⟨(PlannedArrival.merge incoming).plan, (PlannedArrival.merge incoming).exit last⟩)
    (initial : SweepState links plans threshold Label)
    (good : initial.All pendingPred finishedPred) (k : ℕ) :
    (initial.run k).All pendingPred finishedPred := by
  induction k with
  | zero => exact good
  | succ k ih =>
      simp only [run]
      split_ifs
      · exact step_all pendingPred finishedPred @advance_good @exit_good _ _ ih
      · exact ih

end BuyAtBulkTight.Spanner.SweepState
