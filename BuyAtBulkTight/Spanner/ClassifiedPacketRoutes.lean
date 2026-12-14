import BuyAtBulkTight.Spanner.ClassifiedWalks

/-! Propagate actual step orientations through the implemented packet sweep. -/
set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
universe u v w

structure LayerStepBounds {V : Type u} {E : Type v} {links : LinkSystem V E}
    {n : ℕ} (plans : LayerPlans links n) (height : V → ℕ) : Prop where
  intermediate : ∀ plan origin current before,
    current.val + 1 < plans.length plan + 1 →
      (plans.shortcutWalk plan origin current before).Flat height
  shortcut : ∀ plan origin current before,
    (plans.shortcutWalk plan origin current before).Descending height
  exit : ∀ plan, (plans.exitWalk plan).Descending height

namespace PacketArrival
variable {V : Type u} {E : Type v} {L : Type w}
  {links : LinkSystem V E} {threshold : ℝ} {allowance : ℕ} {current : V}

def Layered (height : V → ℕ) (incoming : PacketArrival links threshold L allowance current) : Prop :=
  incoming.packet.routing.Layered height ∧ incoming.arrival.Descending height

@[simp] theorem layered_castCurrent {other : V} (equal : current = other)
    (incoming : PacketArrival links threshold L allowance current) (height : V → ℕ) :
    (incoming.castCurrent equal).Layered height ↔ incoming.Layered height := by
  subst other
  rfl

end PacketArrival

namespace PacketBoundary
variable {V : Type u} {E : Type v} {L : Type w} {links : LinkSystem V E} {threshold : ℝ}

theorem startPacket_layered (current : V) (label : L) (mass : ℝ) (positive : 0 < mass)
    (incoming : List (PacketArrival links threshold L 2 current)) (height : V → ℕ)
    (good : ∀ packet ∈ incoming, packet.Layered height) :
    (startPacket current label mass positive incoming).routing.Layered height := by
  cases incoming with
  | nil => trivial
  | cons head tail =>
      apply RoutedPacket.mergeBoundary_layered _ height
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · trivial
        · exact (good _ (List.get_mem (head :: tail) j)).1
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · trivial
        · exact (good _ (List.get_mem (head :: tail) j)).2

end PacketBoundary

namespace LayerSweep
variable {V : Type u} {E : Type v} {L : Type w}
  {links : LinkSystem V E} {n : ℕ} (plans : LayerPlans links n) {threshold : ℝ}

theorem result_layered (height : V → ℕ) (bounds : LayerStepBounds plans height)
    (seeds : Fin n → RoutedPacket links threshold L)
    (located : ∀ i, (seeds i).origin = plans.node i)
    (good : ∀ i, (seeds i).routing.Layered height) :
    ∀ incoming ∈ (result plans seeds located).finished, incoming.2.Layered height := by
  let pendingPred := fun (cluster : Fin n)
      (incoming : PlannedArrival links plans threshold L cluster) =>
    incoming.packet.routing.Layered height ∧ incoming.arrival.Flat height
  let finishedPred := fun (incoming : ExitedPacket links plans threshold L) =>
    incoming.2.Layered height
  have advance_good : ∀ {cluster m}
      (incoming : Fin (m + 1) → PlannedArrival links plans threshold L cluster),
      (∀ i, pendingPred cluster (incoming i)) →
      ∀ next, pendingPred _ ((PlannedArrival.merge incoming).advance next) := by
    intro cluster m incoming inherited next
    have joined : (PlannedArrival.merge incoming).packet.routing.Layered height :=
      RoutedPacket.mergeOrdinary_layered (fun i => (incoming i).incoming) height
        (fun i => (inherited i).1) (fun i => (inherited i).2)
    refine ⟨joined, ?_⟩
    simpa only [PacketOnPlan.advance, SelectedLinkWalk.Flat,
      SelectedLinkWalk.allSteps_cast] using bounds.intermediate
        (PlannedArrival.merge incoming).plan (PlannedArrival.merge incoming).origin
        (PlannedArrival.merge incoming).current (PlannedArrival.merge incoming).before next
  have exit_good : ∀ {cluster m}
      (incoming : Fin (m + 1) → PlannedArrival links plans threshold L cluster),
      (∀ i, pendingPred cluster (incoming i)) →
      ∀ last, finishedPred
        ⟨(PlannedArrival.merge incoming).plan, (PlannedArrival.merge incoming).exit last⟩ := by
    intro cluster m incoming inherited last
    have joined : (PlannedArrival.merge incoming).packet.routing.Layered height :=
      RoutedPacket.mergeOrdinary_layered (fun i => (incoming i).incoming) height
        (fun i => (inherited i).1) (fun i => (inherited i).2)
    refine ⟨joined, ?_⟩
    apply SelectedLinkWalk.allSteps_append
    · apply (SelectedLinkWalk.allSteps_cast _ _ _ _).mpr
      exact bounds.shortcut (PlannedArrival.merge incoming).plan
        (PlannedArrival.merge incoming).origin (PlannedArrival.merge incoming).current
        (PlannedArrival.merge incoming).before
    · exact bounds.exit (PlannedArrival.merge incoming).plan
  have initialGood : (initial plans seeds located).All pendingPred finishedPred := by
    refine ⟨?_, by simp [initial]⟩
    intro i incoming member
    have equal : incoming = PlannedArrival.initial (seeds i) (located i) := by
      simpa [initial] using member
    subst incoming
    exact ⟨good i, by simp [PlannedArrival.initial, SelectedLinkWalk.Flat,
      SelectedLinkWalk.AllSteps]⟩
  exact (SweepState.run_all pendingPred finishedPred @advance_good @exit_good
    (initial plans seeds located) initialGood n).2

end LayerSweep

namespace PacketLayer
variable {V : Type u} {E : Type v} {L : Type w}
  {links : LinkSystem V E} {n e p : ℕ} (layer : PacketLayer links n e p) {threshold : ℝ}

theorem outbound_layered (height : V → ℕ) (bounds : LayerStepBounds layer.plans height)
    (exceptional : ∀ i, (layer.exceptionalExit i).Descending height)
    (seeds : Fin n ⊕ Fin e → RoutedPacket links threshold L)
    (located : ∀ i, (seeds i).origin = layer.node i)
    (good : ∀ i, (seeds i).routing.Layered height) :
    ∀ i, ∀ incoming ∈ layer.outbound seeds located i, incoming.Layered height := by
  apply layer.outbound_all seeds located (fun _ incoming => incoming.Layered height)
  · intro incoming member
    apply (PacketArrival.layered_castCurrent _ _ height).mpr
    exact LayerSweep.result_layered layer.plans height bounds
      (fun i => seeds (.inl i)) (fun i => located (.inl i))
      (fun i => good (.inl i)) incoming member
  · intro i
    refine ⟨good (.inr i), ?_⟩
    simpa only [exceptionalArrival, SelectedLinkWalk.Descending,
      SelectedLinkWalk.allSteps_cast] using exceptional i

end PacketLayer

namespace LayerNetwork
variable {V : Type u} {E : Type v} {L : Type w}
  {links : LinkSystem V E} (network : LayerNetwork links L) {threshold : ℝ}

def LayeredArrivals (height : V → ℕ) (depth : ℕ)
    (incoming : network.Arrivals (threshold := threshold) depth) : Prop :=
  ∀ i, ∀ packet ∈ incoming i, packet.Layered height

theorem pull_layered (height : V → ℕ) (depth : ℕ)
    (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (good : network.LayeredArrivals height (depth + 1) inherited) :
    ∀ i, ∀ packet ∈ network.pull depth inherited i, packet.Layered height := by
  intro i packet member
  obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
  exact (PacketArrival.layered_castCurrent _ _ height).mpr (good _ old present)

theorem push_layered (height : V → ℕ) (depth : ℕ)
    (outbound : (i : Fin (network.previousCount depth)) →
      List (PacketArrival links threshold L 2 ((network.layer depth).previousNode i)))
    (good : ∀ i, ∀ packet ∈ outbound i, packet.Layered height) :
    network.LayeredArrivals height depth (network.push depth outbound) := by
  intro i packet member
  obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
  exact (PacketArrival.layered_castCurrent _ _ height).mpr (good _ old present)

theorem seeds_layered (height : V → ℕ) (depth : ℕ)
    (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (good : network.LayeredArrivals height (depth + 1) inherited) :
    ∀ i, (network.seeds depth inherited i).routing.Layered height := by
  intro i
  exact PacketBoundary.startPacket_layered _ _ _ _ _ height
    (network.pull_layered height depth inherited good i)

theorem route_layered (height : V → ℕ) (depth : ℕ)
    (inherited : network.Arrivals (threshold := threshold) (depth + 1))
    (bounds : LayerStepBounds (network.layer depth).plans height)
    (exceptional : ∀ i, ((network.layer depth).exceptionalExit i).Descending height)
    (good : network.LayeredArrivals height (depth + 1) inherited) :
    network.LayeredArrivals height depth (network.route depth inherited) := by
  apply network.push_layered
  exact (network.layer depth).outbound_layered height bounds exceptional _ _
    (network.seeds_layered height depth inherited good)

theorem incoming_layered (height : V → ℕ) (fuel depth : ℕ)
    (bounds : ∀ d, LayerStepBounds (network.layer d).plans height)
    (exceptional : ∀ d i, ((network.layer d).exceptionalExit i).Descending height) :
    network.LayeredArrivals height depth (network.incoming (threshold := threshold) fuel depth) := by
  induction fuel generalizing depth with
  | zero => simp [LayeredArrivals, incoming]
  | succ fuel ih =>
      exact network.route_layered height depth _ (bounds depth) (exceptional depth) (ih (depth + 1))

theorem finish_layered (height : V → ℕ) (fuel : ℕ) (root : network.Level 0)
    (bounds : ∀ d, LayerStepBounds (network.layer d).plans height)
    (exceptional : ∀ d i, ((network.layer d).exceptionalExit i).Descending height) :
    (network.finish (threshold := threshold) fuel root).routing.Layered height := by
  exact PacketBoundary.startPacket_layered _ _ _ _ _ height
    (network.incoming_layered height fuel 0 bounds exceptional root)

end LayerNetwork
end BuyAtBulkTight.Spanner
