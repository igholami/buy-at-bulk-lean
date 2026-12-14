import BuyAtBulkTight.Tradeoff.BatchNetworkSupport
import BuyAtBulkTight.Tradeoff.BatchNetworkBounds
import BuyAtBulkTight.Spanner.NetworkRouting

set_option autoImplicit false

namespace BuyAtBulkTight.Tradeoff.BatchNetwork
open Spanner
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) (g : ℝ) (hg : 1 < g)

theorem originalToken_mem_finish (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    network.originalToken level i ∈ (finish network g hg fuel root).tokens := by
  rw [finish_tokens network g hg fuel root unique, Multiset.mem_add]
  by_cases zero : level = 0
  · subst level
    rw [unique i]
    exact Or.inl (Multiset.mem_singleton_self _)
  · exact Or.inr (network.originalToken_mem_deeper fuel 0 level (Nat.pos_of_ne_zero zero)
      (by simpa using within) i)

noncomputable def leafFor (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) : (finish network g hg fuel root).tree.Leaf :=
  Classical.choose (((finish network g hg fuel root).mem_tokens _).mp
    (originalToken_mem_finish network g hg fuel root unique level within i))

theorem leafFor_token (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (finish network g hg fuel root).token (leafFor network g hg fuel root unique level within i) =
      network.originalToken level i :=
  Classical.choose_spec (((finish network g hg fuel root).mem_tokens _).mp
    (originalToken_mem_finish network g hg fuel root unique level within i))

theorem leafFor_source (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (finish network g hg fuel root).routing.source (leafFor network g hg fuel root unique level within i) =
      network.node level i :=
  congrArg (fun token : Label × Vertex × ℝ => token.2.1)
    (leafFor_token network g hg fuel root unique level within i)

theorem leafFor_mass (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (finish network g hg fuel root).tree.initialMass (leafFor network g hg fuel root unique level within i) =
      network.mass level i :=
  congrArg (fun token : Label × Vertex × ℝ => token.2.2)
    (leafFor_token network g hg fuel root unique level within i)

noncomputable def routeFor (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) : SelectedLinkWalk links (network.node level i) (network.node 0 root) :=
  ((finish network g hg fuel root).routing.toWalk (leafFor network g hg fuel root unique level within i)).cast
    (leafFor_source network g hg fuel root unique level within i) (finish_origin network g hg fuel root)

theorem routeFor_usesOnly (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (routeFor network g hg fuel root unique level within i).UsesOnly (selected network g hg fuel 0) := by
  have supported := (finish network g hg fuel root).routing.toWalk_usesOnly
    (selected network g hg fuel 0) (finish_usesOnly network g hg fuel root)
    (leafFor network g hg fuel root unique level within i)
  intro link member
  exact supported link (by simpa [routeFor] using member)

theorem routeFor_cost (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) (price : Link → ℝ) (originCost boundaryCost : ℝ)
    (origin_nonneg : 0 ≤ originCost) (boundary_nonneg : 0 ≤ boundaryCost)
    (local_bounds : ∀ d, LayerRouteBounds (network.layer d).plans price originCost boundaryCost)
    (exceptional_bound : ∀ d j, ((network.layer d).exceptionalExit j).cost price ≤ boundaryCost)
    (initial_one : network.mass level i = 1) (N : ℝ)
    (mass_le : (finish network g hg fuel root).tree.mass ≤ N) :
    (routeFor network g hg fuel root unique level within i).cost price ≤
      2*originCost*(Real.log N/Real.log g) + boundaryCost*fuel := by
  unfold routeFor
  erw [SelectedLinkWalk.cost_cast]
  exact finish_leaf_cost network g hg fuel root price originCost boundaryCost
    origin_nonneg boundary_nonneg local_bounds exceptional_bound
    (leafFor network g hg fuel root unique level within i)
    ((leafFor_mass network g hg fuel root unique level within i).trans initial_one) N mass_le

#print axioms routeFor_usesOnly
#print axioms routeFor_cost

end BuyAtBulkTight.Tradeoff.BatchNetwork
