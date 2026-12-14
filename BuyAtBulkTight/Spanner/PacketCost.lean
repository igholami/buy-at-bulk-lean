import BuyAtBulkTight.Spanner.PacketForest
import BuyAtBulkTight.Spanner.WeightedLinkWalk

set_option autoImplicit false

/-! # Weighted costs of constructed packet routes
Only individual stored arrival walks are assumed to satisfy local bounds.
The complete route bound is derived from the actual merger construction. -/

namespace BuyAtBulkTight.Spanner.PacketRouting
universe u v
variable {Vertex : Type u} {Link : Type v} {links : LinkSystem Vertex Link} {threshold : ℝ}

def CostBounds (price : Link → ℝ) (originCost boundaryCost : ℝ) :
    {T : MergeTree} → {origin : Vertex} → PacketRouting links threshold T origin → Prop
  | _, _, .leaf _ _ _ => True
  | _, _, .restart _ _ _ children arrivals _ _ =>
      (∀ i, CostBounds price originCost boundaryCost (children i)) ∧
      (∀ i, (arrivals i).cost price ≤ originCost)
  | _, _, .retain _ _ _ children arrivals _ _ =>
      (∀ i, CostBounds price originCost boundaryCost (children i)) ∧
      (∀ i, (arrivals i).cost price ≤ originCost)
  | _, _, .boundary _ _ _ children arrivals _ =>
      (∀ i, CostBounds price originCost boundaryCost (children i)) ∧
      (∀ i, (arrivals i).cost price ≤ boundaryCost)

@[simp] theorem costBounds_castOrigin {T : MergeTree} {origin other : Vertex}
    (equal : origin = other) (routing : PacketRouting links threshold T origin)
    (price : Link → ℝ) (originCost boundaryCost : ℝ) :
    (routing.castOrigin equal).CostBounds price originCost boundaryCost ↔
      routing.CostBounds price originCost boundaryCost := by
  subst other
  rfl

theorem cost_le {T : MergeTree} {origin : Vertex}
    (routing : PacketRouting links threshold T origin)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (bounded : routing.CostBounds price originCost boundaryCost) (terminal : T.Leaf) :
    (routing.toWalk terminal).cost price ≤
      originCost * (T.originHops threshold terminal : ℝ) +
        boundaryCost * (T.freeCount terminal : ℝ) := by
  induction routing with
  | leaf vertex initialMass positive =>
      simp [toWalk, SelectedLinkWalk.cost, MergeTree.originHops, MergeTree.freeCount]
  | @restart n trees origins current children arrivals short guard ih =>
      rcases terminal with ⟨i, terminal⟩
      have child := ih i (bounded.1 i) terminal
      have test : threshold * (trees (Meeting.winner (fun j => (trees j).mass))).mass ≤
          Meeting.total (fun j => (trees j).mass) := guard
      have charge : Meeting.branchCharge threshold false (fun j => (trees j).mass) i = 1 := by
        simp [Meeting.branchCharge, Meeting.originCharge, test]
      simp only [toWalk, source, SelectedLinkWalk.cost_append, MergeTree.originHops,
        MergeTree.freeCount, Bool.false_eq_true, ite_false, Nat.add_zero, charge,
        Nat.cast_add, Nat.cast_one]
      have arrival := bounded.2 i
      linarith
  | @retain n trees origins current children arrivals short guard ih =>
      rcases terminal with ⟨i, terminal⟩
      have child := ih i (bounded.1 i) terminal
      have test : ¬threshold * (trees (Meeting.winner (fun j => (trees j).mass))).mass ≤
          Meeting.total (fun j => (trees j).mass) := guard
      by_cases winner : i = packetWinner trees
      · subst i
        simpa [toWalk, source, MergeTree.originHops, MergeTree.freeCount,
          Meeting.branchCharge, Meeting.originCharge, packetWinner, test] using child
      · have loser : i ≠ Meeting.winner (fun j => (trees j).mass) := winner
        have charge : Meeting.branchCharge threshold false (fun j => (trees j).mass) i = 2 := by
          simp [Meeting.branchCharge, Meeting.originCharge, test, loser]
        simp only [toWalk, source, dite_eq_right winner, SelectedLinkWalk.cost_append,
          SelectedLinkWalk.cost_reverse, MergeTree.originHops, MergeTree.freeCount,
          Bool.false_eq_true, ite_false, Nat.add_zero, charge, Nat.cast_add, Nat.cast_ofNat]
        have arrival := bounded.2 i
        have winningArrival := bounded.2 (packetWinner trees)
        linarith
  | @boundary n trees origins current children arrivals short ih =>
      rcases terminal with ⟨i, terminal⟩
      have child := ih i (bounded.1 i) terminal
      have arrival := bounded.2 i
      simp only [toWalk, source, SelectedLinkWalk.cost_append, MergeTree.originHops,
        MergeTree.freeCount, Meeting.branchCharge, ite_true, Nat.add_zero,
        Nat.cast_add, Nat.cast_one]
      linarith

end BuyAtBulkTight.Spanner.PacketRouting

namespace BuyAtBulkTight.Spanner.RoutedPacket
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ}

theorem mergeOrdinary_costBounds {n : ℕ} {current : Vertex}
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 1 current)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (children : ∀ i, (incoming i).packet.routing.CostBounds price originCost boundaryCost)
    (arrivals : ∀ i, (incoming i).arrival.cost price ≤ originCost) :
    (mergeOrdinary incoming).routing.CostBounds price originCost boundaryCost := by
  classical
  by_cases restart : packetRestart threshold (arrivalTrees incoming)
  · simpa [mergeOrdinary, ordinaryRouting, restart, PacketRouting.CostBounds] using And.intro children arrivals
  · simpa [mergeOrdinary, ordinaryRouting, restart, PacketRouting.CostBounds] using And.intro children arrivals

theorem mergeBoundary_costBounds {n : ℕ} {current : Vertex}
    (incoming : Fin (n + 1) → PacketArrival links threshold Label 2 current)
    (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (children : ∀ i, (incoming i).packet.routing.CostBounds price originCost boundaryCost)
    (arrivals : ∀ i, (incoming i).arrival.cost price ≤ boundaryCost) :
    (mergeBoundary incoming).routing.CostBounds price originCost boundaryCost :=
  ⟨children, arrivals⟩

end BuyAtBulkTight.Spanner.RoutedPacket
