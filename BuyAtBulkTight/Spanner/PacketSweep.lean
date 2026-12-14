import BuyAtBulkTight.Spanner.LayerPlans
import BuyAtBulkTight.Spanner.PacketForest

set_option autoImplicit false

/-!
# One actual packet-processing step

At an ordinary cluster the largest incoming packet supplies the continuing
plan. The threshold rule determines whether its origin is retained. Exactly
one concrete shortcut ID is chosen and the merged packet is forwarded to a
strictly later ordinary cluster or to its designated exit. All packet leaves,
labels, sources, and initial masses survive the operation.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v w

structure PacketOnPlan {Vertex : Type u} {Link : Type v} (links : LinkSystem Vertex Link)
    {n : ℕ} (plans : LayerPlans links n) (threshold : ℝ) (Label : Type w) (cluster : Fin n) where
  plan : Fin n
  origin : Fin (plans.length plan + 1)
  current : Fin (plans.length plan + 1)
  before : origin ≤ current
  located : plans.step plan current = cluster
  packet : RoutedPacket links threshold Label
  origin_on_plan : packet.origin = plans.node (plans.step plan origin)

structure PlannedArrival {Vertex : Type u} {Link : Type v} (links : LinkSystem Vertex Link)
    {n : ℕ} (plans : LayerPlans links n) (threshold : ℝ) (Label : Type w) (cluster : Fin n)
    extends PacketOnPlan links plans threshold Label cluster where
  arrival : SelectedLinkWalk links packet.origin (plans.node cluster)
  short : arrival.length ≤ 1

namespace PlannedArrival
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n}
  {threshold : ℝ} {cluster : Fin n}

def incoming (packet : PlannedArrival links plans threshold Label cluster) :
    PacketArrival links threshold Label 1 (plans.node cluster) :=
  ⟨packet.packet, packet.arrival, packet.short⟩

def UsesOnly (selected : Finset Link) (packet : PlannedArrival links plans threshold Label cluster) : Prop :=
  packet.incoming.UsesOnly selected

theorem usesOnly_mono (packet : PlannedArrival links plans threshold Label cluster)
    {selected larger : Finset Link} (supported : packet.UsesOnly selected)
    (subset : selected ⊆ larger) : packet.UsesOnly larger :=
  packet.incoming.usesOnly_mono supported subset

noncomputable def initial (packet : RoutedPacket links threshold Label)
    (located : packet.origin = plans.node cluster) :
    PlannedArrival links plans threshold Label cluster where
  plan := cluster
  origin := 0
  current := 0
  before := le_rfl
  located := plans.first cluster
  packet := packet
  origin_on_plan := by simpa only [plans.first] using located
  arrival := (SelectedLinkWalk.nil packet.origin).cast rfl located
  short := by simp [SelectedLinkWalk.length]

theorem initial_usesOnly (packet : RoutedPacket links threshold Label)
    (located : packet.origin = plans.node cluster) (selected : Finset Link)
    (supported : packet.UsesOnly selected) :
    (initial packet located).UsesOnly selected := by
  refine ⟨supported, ?_⟩
  intro link member
  simpa [initial, incoming, SelectedLinkWalk.used] using member

noncomputable def merge {m : ℕ}
    (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster) :
    PacketOnPlan links plans threshold Label cluster := by
  classical
  let arrivals := fun i => (incoming i).incoming
  let trees := RoutedPacket.arrivalTrees arrivals
  let winner := incoming (packetWinner trees)
  exact {
    plan := winner.plan
    origin := if packetRestart threshold trees then winner.current else winner.origin
    current := winner.current
    before := by split_ifs; exact le_rfl; exact winner.before
    located := winner.located
    packet := RoutedPacket.mergeOrdinary arrivals
    origin_on_plan := by
      change RoutedPacket.mergedOrigin arrivals = _
      dsimp only [trees]
      by_cases restart : packetRestart threshold (RoutedPacket.arrivalTrees arrivals)
      · simp only [RoutedPacket.mergedOrigin, restart, ite_true]
        exact congrArg plans.node winner.located.symm
      · simp only [RoutedPacket.mergedOrigin, restart, ite_false]
        exact winner.origin_on_plan }

@[simp] theorem merge_packet {m : ℕ}
    (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster) :
    (merge incoming).packet = RoutedPacket.mergeOrdinary (fun i => (incoming i).incoming) := rfl

theorem merge_tokens {m : ℕ}
    (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster) :
    (merge incoming).packet.tokens = ∑ i, (incoming i).packet.tokens :=
  RoutedPacket.mergeOrdinary_tokens (fun i => (incoming i).incoming)

theorem merge_usesOnly {m : ℕ}
    (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster)
    (selected : Finset Link) (supported : ∀ i, (incoming i).UsesOnly selected) :
    (merge incoming).packet.UsesOnly selected :=
  RoutedPacket.mergeOrdinary_usesOnly (fun i => (incoming i).incoming) selected supported

end PlannedArrival

abbrev ExitedPacket {Vertex : Type u} {Link : Type v} (links : LinkSystem Vertex Link)
    {n : ℕ} (plans : LayerPlans links n) (threshold : ℝ) (Label : Type w) :=
  (plan : Fin n) × PacketArrival links threshold Label 2 (plans.exitTarget plan)

namespace PacketOnPlan
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n}
  {threshold : ℝ} {cluster : Fin n}

def chosenLink (packet : PacketOnPlan links plans threshold Label cluster) : Link :=
  plans.shortcut packet.plan packet.origin packet.current packet.before

theorem chosenLink_affordable (packet : PacketOnPlan links plans threshold Label cluster) :
    plans.price packet.chosenLink ≤ plans.activity cluster := by
  simpa only [packet.located, chosenLink] using
    plans.shortcut_affordable packet.plan packet.origin packet.current packet.before

noncomputable def advance (packet : PacketOnPlan links plans threshold Label cluster)
    (next : packet.current.val + 1 < plans.length packet.plan + 1) :
    PlannedArrival links plans threshold Label
      (plans.step packet.plan ⟨packet.current.val + 1, next⟩) where
  plan := packet.plan
  origin := packet.origin
  current := ⟨packet.current.val + 1, next⟩
  before := packet.before.trans (Nat.le_succ _)
  located := rfl
  packet := packet.packet
  origin_on_plan := packet.origin_on_plan
  arrival := (plans.shortcutWalk packet.plan packet.origin packet.current packet.before).cast
    packet.origin_on_plan.symm (by simp [LayerPlans.nextVertex, next])
  short := by simp

theorem advance_later (packet : PacketOnPlan links plans threshold Label cluster)
    (next : packet.current.val + 1 < plans.length packet.plan + 1) :
    cluster < plans.step packet.plan ⟨packet.current.val + 1, next⟩ := by
  simpa only [packet.located] using plans.current_lt_next packet.plan packet.current next

noncomputable def exit (packet : PacketOnPlan links plans threshold Label cluster)
    (last : ¬packet.current.val + 1 < plans.length packet.plan + 1) :
    PacketArrival links threshold Label 2 (plans.exitTarget packet.plan) where
  packet := packet.packet
  arrival := ((plans.shortcutWalk packet.plan packet.origin packet.current packet.before).cast
    packet.origin_on_plan.symm (by simp [LayerPlans.nextVertex, last])).append (plans.exitWalk packet.plan)
  short := by
    simpa only [SelectedLinkWalk.length_append, SelectedLinkWalk.length_cast,
      LayerPlans.shortcutWalk_length] using Nat.add_le_add_left (plans.exit_short packet.plan) 1

theorem advance_usesOnly (packet : PacketOnPlan links plans threshold Label cluster)
    (next : packet.current.val + 1 < plans.length packet.plan + 1)
    (selected : Finset Link) (supported : packet.packet.UsesOnly selected)
    (bought : packet.chosenLink ∈ selected) :
    (packet.advance next).UsesOnly selected := by
  refine ⟨supported, ?_⟩
  intro link member
  have equality : link = packet.chosenLink := by
    simpa [advance, PlannedArrival.incoming, chosenLink] using member
  simpa [equality] using bought

theorem exit_usesOnly (packet : PacketOnPlan links plans threshold Label cluster)
    (last : ¬packet.current.val + 1 < plans.length packet.plan + 1)
    (selected : Finset Link) (supported : packet.packet.UsesOnly selected)
    (bought : packet.chosenLink ∈ selected) (exits : plans.preselected ⊆ selected) :
    (packet.exit last).UsesOnly selected := by
  refine ⟨supported, SelectedLinkWalk.usesOnly_append ?_ ?_⟩
  · intro link member
    have equality : link = packet.chosenLink := by
      simpa [exit, chosenLink] using member
    simpa [equality] using bought
  · exact SelectedLinkWalk.usesOnly_mono (plans.exit_supported packet.plan) exits

end PacketOnPlan
end BuyAtBulkTight.Spanner
