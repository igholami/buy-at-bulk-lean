import BuyAtBulkTight.Tradeoff.AssignmentGeometry
import BuyAtBulkTight.Spanner.PacketBounds
import BuyAtBulkTight.Spanner.PacketCost

/-! Growth, layer-depth and route-cost invariants of the actual meeting. -/
noncomputable section
namespace BuyAtBulkTight.Tradeoff
open BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
    {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n}
    {g : ℝ} {cluster : Fin n}

theorem mergeSet_safeGrowth {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hg : 1 < g) (incoming : ι → PlannedArrival links plans g Label cluster)
    (hs : ∀ i, SafeGrowth g (incoming i).packet.tree)
    (j : ι) (hj : j ∈ survivors g (fun i => (incoming i).packet.tree.mass)) :
    SafeGrowth g (mergeSet incoming (assigned g (fun i => (incoming i).packet.tree.mass) j)
      ⟨j, assigned_self g _ j hj⟩).packet.tree := by
  change SafeGrowth g (.merge _ (fun a =>
    (incoming (enumerate (assigned g (fun i => (incoming i).packet.tree.mass) j)
      ⟨j, assigned_self g _ j hj⟩ a).val).packet.tree) false)
  refine ⟨fun a => hs _, ?_⟩
  intro a ha
  apply assigned_local_growth g hg (fun i => (incoming i).packet.tree.mass)
    (fun i => (incoming i).packet.mass_pos) j hj a
  simpa only [Meeting.branchCharge, Bool.false_eq_true, if_false] using ha

theorem mergeSet_freeBound {ι : Type*} [DecidableEq ι]
    (incoming : ι → PlannedArrival links plans g Label cluster)
    (S : Finset ι) (hS : S.Nonempty) (depth : ℕ)
    (hs : ∀ i ∈ S, (incoming i).packet.FreeBound depth) :
    (mergeSet incoming S hS).packet.FreeBound depth :=
  RoutedPacket.mergeOrdinary_freeBound _ depth
    (fun a => hs _ (enumerate S hS a).property)

theorem mergeSet_costBounds {ι : Type*} [DecidableEq ι]
    (incoming : ι → PlannedArrival links plans g Label cluster)
    (S : Finset ι) (hS : S.Nonempty) (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (hs : ∀ i ∈ S, (incoming i).packet.routing.CostBounds price originCost boundaryCost)
    (ha : ∀ i ∈ S, (incoming i).arrival.cost price ≤ originCost) :
    (mergeSet incoming S hS).packet.routing.CostBounds price originCost boundaryCost :=
  RoutedPacket.mergeOrdinary_costBounds _ price originCost boundaryCost
    (fun a => hs _ (enumerate S hS a).property) (fun a => ha _ (enumerate S hS a).property)

theorem meetFamily_safeGrowth {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hg : 1 < g) (incoming : ι → PlannedArrival links plans g Label cluster)
    (hs : ∀ i, SafeGrowth g (incoming i).packet.tree) :
    ∀ packet ∈ meetFamily hg incoming, SafeGrowth g packet.packet.tree := by
  intro packet hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact mergeSet_safeGrowth hg incoming hs j.val j.property

theorem meet_safeGrowth (hg : 1 < g) (incoming : List (PlannedArrival links plans g Label cluster))
    (hs : ∀ packet ∈ incoming, SafeGrowth g packet.packet.tree) :
    ∀ packet ∈ meet hg incoming, SafeGrowth g packet.packet.tree := by
  cases incoming with
  | nil => simp [meet]
  | cons head tail =>
      exact meetFamily_safeGrowth hg _ (fun i => hs _ (IndexedPackets.family_mem head tail i))

theorem meetFamily_freeBound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hg : 1 < g) (incoming : ι → PlannedArrival links plans g Label cluster) (depth : ℕ)
    (hs : ∀ i, (incoming i).packet.FreeBound depth) :
    ∀ packet ∈ meetFamily hg incoming, packet.packet.FreeBound depth := by
  intro packet hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact mergeSet_freeBound incoming _ _ depth (fun i _ => hs i)

theorem meet_freeBound (hg : 1 < g) (incoming : List (PlannedArrival links plans g Label cluster))
    (depth : ℕ) (hs : ∀ packet ∈ incoming, packet.packet.FreeBound depth) :
    ∀ packet ∈ meet hg incoming, packet.packet.FreeBound depth := by
  cases incoming with
  | nil => simp [meet]
  | cons head tail =>
      exact meetFamily_freeBound hg _ depth (fun i => hs _ (IndexedPackets.family_mem head tail i))

theorem meetFamily_costBounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hg : 1 < g) (incoming : ι → PlannedArrival links plans g Label cluster)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (hs : ∀ i, (incoming i).packet.routing.CostBounds price originCost boundaryCost)
    (ha : ∀ i, (incoming i).arrival.cost price ≤ originCost) :
    ∀ packet ∈ meetFamily hg incoming, packet.packet.routing.CostBounds price originCost boundaryCost := by
  intro packet hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact mergeSet_costBounds incoming _ _ price originCost boundaryCost (fun i _ => hs i) (fun i _ => ha i)

theorem meet_costBounds (hg : 1 < g) (incoming : List (PlannedArrival links plans g Label cluster))
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (hs : ∀ packet ∈ incoming, packet.packet.routing.CostBounds price originCost boundaryCost)
    (ha : ∀ packet ∈ incoming, packet.arrival.cost price ≤ originCost) :
    ∀ packet ∈ meet hg incoming, packet.packet.routing.CostBounds price originCost boundaryCost := by
  cases incoming with
  | nil => simp [meet]
  | cons head tail =>
      exact meetFamily_costBounds hg _ price originCost boundaryCost
        (fun i => hs _ (IndexedPackets.family_mem head tail i))
        (fun i => ha _ (IndexedPackets.family_mem head tail i))

end BuyAtBulkTight.Tradeoff
