import BuyAtBulkTight.Spanner.NetworkRouting

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner.LayerNetwork
open scoped BigOperators
universe u v w
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} (network : LayerNetwork links Label) {threshold : ℝ}

theorem deeperTokens_property (pred : Label × Vertex × ℝ → Prop)
    (original : ∀ depth i, pred (network.originalToken depth i)) (fuel depth : ℕ) :
    ∀ token ∈ network.deeperTokens fuel depth, pred token := by
  induction fuel generalizing depth with
  | zero => simp [deeperTokens]
  | succ fuel ih =>
      intro token member
      rcases Multiset.mem_add.mp member with here | later
      · rcases Multiset.mem_sum.mp here with ⟨i, _, member⟩
        have equal : token = network.originalToken (depth + 1) i := Multiset.mem_singleton.mp member
        rw [equal]
        exact original _ _
      · exact ih (depth + 1) token later

theorem finish_tokens_property (pred : Label × Vertex × ℝ → Prop)
    (original : ∀ depth i, pred (network.originalToken depth i)) (fuel : ℕ)
    (root : network.Level 0) (unique : ∀ i : network.Level 0, i = root) :
    ∀ token ∈ (network.finish (threshold := threshold) fuel root).tokens, pred token := by
  intro token member
  rw [network.finish_tokens fuel root unique, Multiset.mem_add] at member
  rcases member with here | deeper
  · have equal : token = network.originalToken 0 root := Multiset.mem_singleton.mp here
    rw [equal]
    exact original _ _
  · exact network.deeperTokens_property pred original fuel 0 token deeper

theorem finish_initialMass_rule (massOf : Label → Vertex → ℝ)
    (original : ∀ depth i, network.mass depth i = massOf (network.label depth i) (network.node depth i))
    (fuel : ℕ) (root : network.Level 0) (unique : ∀ i : network.Level 0, i = root)
    (terminal : (network.finish (threshold := threshold) fuel root).tree.Leaf) :
    (network.finish (threshold := threshold) fuel root).tree.initialMass terminal =
      massOf ((network.finish (threshold := threshold) fuel root).label terminal)
        ((network.finish (threshold := threshold) fuel root).routing.source terminal) :=
  (network.finish (threshold := threshold) fuel root).initialMass_of_tokens massOf
    (network.finish_tokens_property (fun token => token.2.2 = massOf token.1 token.2.1) original fuel root unique) terminal

theorem finish_unitMass (original : ∀ depth i, network.mass depth i = 1)
    (fuel : ℕ) (root : network.Level 0) (unique : ∀ i : network.Level 0, i = root) :
    ∀ terminal, (network.finish (threshold := threshold) fuel root).tree.initialMass terminal = 1 :=
  network.finish_initialMass_rule (fun _ _ => 1) original fuel root unique

end BuyAtBulkTight.Spanner.LayerNetwork
