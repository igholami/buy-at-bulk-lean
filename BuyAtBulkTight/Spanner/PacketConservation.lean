import BuyAtBulkTight.Spanner.PacketForest

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v w

def tokenCardHom (Token : Type u) : Multiset Token →+ ℕ where
  toFun := Multiset.card
  map_zero' := rfl
  map_add' := Multiset.card_add

def tokenMassHom (Label : Type u) (Vertex : Type v) : Multiset (Label × Vertex × ℝ) →+ ℝ where
  toFun := fun tokens => (tokens.map (fun token => token.2.2)).sum
  map_zero' := by simp
  map_add' := by intro first second; simp

namespace RoutedPacket
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {threshold : ℝ}

theorem tokens_card (packet : RoutedPacket links threshold Label) :
    packet.tokens.card = Fintype.card packet.tree.Leaf := by
  change tokenCardHom _ packet.tokens = _
  rw [tokens, map_sum]
  change (∑ _ : packet.tree.Leaf, (1 : ℕ)) = Fintype.card packet.tree.Leaf
  simp

theorem tokens_mass (packet : RoutedPacket links threshold Label) :
    tokenMassHom Label Vertex packet.tokens = packet.tree.mass := by
  rw [tokens, map_sum]
  change (∑ terminal, (Multiset.map (fun token : Label × Vertex × ℝ => token.2.2)
    {packet.token terminal}).sum) = packet.tree.mass
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  exact packet.tree.sum_initialMass

theorem initialMass_of_tokens (packet : RoutedPacket links threshold Label)
    (massOf : Label → Vertex → ℝ)
    (valid : ∀ token ∈ packet.tokens, token.2.2 = massOf token.1 token.2.1)
    (terminal : packet.tree.Leaf) :
    packet.tree.initialMass terminal = massOf (packet.label terminal) (packet.routing.source terminal) :=
  valid (packet.token terminal) ((packet.mem_tokens _).mpr ⟨terminal, rfl⟩)

end RoutedPacket
end BuyAtBulkTight.Spanner
