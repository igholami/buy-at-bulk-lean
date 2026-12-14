import BuyAtBulkTight.Spanner.NetworkSupport
import BuyAtBulkTight.Spanner.PacketConservation

set_option autoImplicit false

/-! # Recovering a bought route for every original cluster and label -/

namespace BuyAtBulkTight.Spanner.LayerNetwork
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) {threshold : ℝ}

def originalToken (depth : ℕ) (i : network.Level depth) : Label × Vertex × ℝ :=
  (network.label depth i, network.node depth i, network.mass depth i)

theorem originalToken_mem_level (depth : ℕ) (i : network.Level depth) :
    network.originalToken depth i ∈ network.levelTokens depth := by
  apply Multiset.mem_sum.mpr
  exact ⟨i, Finset.mem_univ i, Multiset.mem_singleton_self _⟩

theorem originalToken_mem_deeper (fuel depth level : ℕ)
    (lower : depth < level) (upper : level ≤ depth + fuel) (i : network.Level level) :
    network.originalToken level i ∈ network.deeperTokens fuel depth := by
  induction fuel generalizing depth with
  | zero => omega
  | succ fuel ih =>
      rw [deeperTokens, Multiset.mem_add]
      by_cases first : level = depth + 1
      · subst level
        exact Or.inl (network.originalToken_mem_level (depth + 1) i)
      · exact Or.inr (ih (depth + 1) (by omega) (by omega))

theorem originalToken_mem_finish (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    network.originalToken level i ∈ (network.finish (threshold := threshold) fuel root).tokens := by
  rw [network.finish_tokens fuel root unique, Multiset.mem_add]
  by_cases zero : level = 0
  · subst level
    rw [unique i]
    exact Or.inl (Multiset.mem_singleton_self _)
  · exact Or.inr (network.originalToken_mem_deeper fuel 0 level (Nat.pos_of_ne_zero zero) (by simpa using within) i)

noncomputable def leafFor (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) : (network.finish (threshold := threshold) fuel root).tree.Leaf :=
  Classical.choose (((network.finish (threshold := threshold) fuel root).mem_tokens _).mp
    (network.originalToken_mem_finish fuel root unique level within i))

theorem leafFor_token (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (network.finish (threshold := threshold) fuel root).token (network.leafFor fuel root unique level within i) =
      network.originalToken level i :=
  Classical.choose_spec (((network.finish (threshold := threshold) fuel root).mem_tokens _).mp
    (network.originalToken_mem_finish fuel root unique level within i))

theorem leafFor_source (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (network.finish (threshold := threshold) fuel root).routing.source (network.leafFor fuel root unique level within i) =
      network.node level i :=
  congrArg (fun token : Label × Vertex × ℝ => token.2.1) (network.leafFor_token fuel root unique level within i)

theorem leafFor_mass (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (network.finish (threshold := threshold) fuel root).tree.initialMass (network.leafFor fuel root unique level within i) =
      network.mass level i :=
  congrArg (fun token : Label × Vertex × ℝ => token.2.2) (network.leafFor_token fuel root unique level within i)

noncomputable def routeFor (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) : SelectedLinkWalk links (network.node level i) (network.node 0 root) :=
  ((network.finish (threshold := threshold) fuel root).routing.toWalk
    (network.leafFor fuel root unique level within i)).cast
      (network.leafFor_source fuel root unique level within i) (network.finish_origin fuel root)

theorem routeFor_usesOnly (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (network.routeFor (threshold := threshold) fuel root unique level within i).UsesOnly
      (network.selected (threshold := threshold) fuel 0) := by
  have supported := (network.finish (threshold := threshold) fuel root).routing.toWalk_usesOnly
    (network.selected (threshold := threshold) fuel 0) (network.finish_usesOnly fuel root)
    (network.leafFor fuel root unique level within i)
  intro link member
  exact supported link (by simpa [routeFor] using member)

theorem routeFor_length (fuel : ℕ) (root : network.Level 0)
    (unique : ∀ i : network.Level 0, i = root) (level : ℕ) (within : level ≤ fuel)
    (i : network.Level level) :
    (network.routeFor (threshold := threshold) fuel root unique level within i).length ≤
      (network.finish (threshold := threshold) fuel root).tree.originHops threshold
        (network.leafFor fuel root unique level within i) + 2 * fuel := by
  have bound := (network.finish (threshold := threshold) fuel root).routing.length_le
    (network.leafFor fuel root unique level within i)
  have depth := network.finish_freeBound (threshold := threshold) fuel root
    (network.leafFor fuel root unique level within i)
  simpa [routeFor] using bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 depth) _)

end BuyAtBulkTight.Spanner.LayerNetwork
