import BuyAtBulkTight.LowerBound.RouteWitness
import BuyAtBulkTight.LowerBound.WitnessFamily
import BuyAtBulkTight.LowerBound.EdgeSums

/-! The buying/rental lower bound for arbitrary simple integral routings in
the constructed graph. The witness condition is proved from the routes. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators

noncomputable def routeLength {m u : ℕ} (q : ℕ) {v w : Vertex m u}
    (p : (graph m u).Walk v w) : ℚ :=
  ∑ a : Resource m u, if resourceEdge a ∈ p.edges then length q a else 0

theorem routeLength_nonneg {m u : ℕ} (q : ℕ) {v w : Vertex m u}
    (p : (graph m u).Walk v w) : 0 ≤ routeLength q p := by
  apply Finset.sum_nonneg
  intro a ha
  split_ifs
  · exact length_nonneg q a
  · exact le_rfl

theorem resource_length_le_routeLength {m u : ℕ} (q : ℕ) {v w : Vertex m u}
    (p : (graph m u).Walk v w) (a : Resource m u) (ha : resourceEdge a ∈ p.edges) :
    length q a ≤ routeLength q p := by
  classical
  calc
    _ = if resourceEdge a ∈ p.edges then length q a else 0 := by simp [ha]
    _ ≤ ∑ b : Resource m u, if resourceEdge b ∈ p.edges then length q b else 0 := by
      apply Finset.single_le_sum (f := fun b : Resource m u =>
        if resourceEdge b ∈ p.edges then length q b else 0)
      · intro b hb
        split_ifs
        · exact length_nonneg q b
        · exact le_rfl
      · exact Finset.mem_univ a

theorem next_level_length_le {m q : ℕ} (hq : 2 ≤ q) (i k : Request m)
    (hik : i.1.val < k.1.val) :
    (q : ℚ) * connectorLength q i ≤ connectorLength q k := by
  have hqn : 1 ≤ q := by omega
  have hpow : q ^ (i.1.val + 1) ≤ q ^ k.1.val :=
    Nat.pow_le_pow_right hqn (by omega)
  have hpowQ : (q : ℚ) ^ (i.1.val + 1) ≤ (q : ℚ) ^ k.1.val := by exact_mod_cast hpow
  simpa [connectorLength, pow_succ, mul_comm] using hpowQ

theorem demand_times_next_level {m q : ℕ} (hq : 0 < q) (i : Request m) :
    demand q i * ((q : ℚ) * connectorLength q i) = halfWidth i := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hW : connectorLength q i ≠ 0 := ne_of_gt (connectorLength_pos hq i)
  exact div_mul_cancel₀ _ (mul_ne_zero hq' hW)

def ShortRoute {m u : ℕ} (i : Request m)
    (p : (graph m u).Path (.source i) .root) : Prop :=
  (∀ k d, resourceEdge (.sourceConnector k d) ∈ p.val.edges → k.1.val ≤ i.1.val) ∧
  (∀ k d, resourceEdge (.rootConnector k d) ∈ p.val.edges → k.1.val ≤ i.1.val)

/-- A route that uses a longer connector pays its entire request weight in
rental. -/
theorem long_route_rental {m u q : ℕ} (hq : 2 ≤ q) (i : Request m)
    (p : (graph m u).Path (.source i) .root) (hlong : ¬ ShortRoute i p) :
    (halfWidth i : ℚ) ≤ demand q i * routeLength q p.val := by
  have hqp : 0 < q := by omega
  have hstep : ∀ k : Request m, i.1.val < k.1.val →
      connectorLength q k ≤ routeLength q p.val →
      (halfWidth i : ℚ) ≤ demand q i * routeLength q p.val := by
    intro k hlev hlen
    calc
      _ = demand q i * ((q : ℚ) * connectorLength q i) := (demand_times_next_level hqp i).symm
      _ ≤ demand q i * connectorLength q k :=
        mul_le_mul_of_nonneg_left (next_level_length_le hq i k hlev) (demand_pos hqp i).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hlen (demand_pos hqp i).le
  rcases not_and_or.mp hlong with hsrc | hroot
  · obtain ⟨k, hk⟩ := not_forall.mp hsrc
    obtain ⟨d, hd⟩ := not_forall.mp hk
    obtain ⟨huse, hlev⟩ := not_imp.mp hd
    exact hstep k (by omega) (resource_length_le_routeLength q p.val (.sourceConnector k d) huse)
  · obtain ⟨k, hk⟩ := not_forall.mp hroot
    obtain ⟨d, hd⟩ := not_forall.mp hk
    obtain ⟨huse, hlev⟩ := not_imp.mp hd
    exact hstep k (by omega) (resource_length_le_routeLength q p.val (.rootConnector k d) huse)

/-- The manuscript's complete weight charge, before converting the edge
union and the route lengths to the canonical LP's cost functions. -/
theorem graph_integral_charge {m u q : ℕ} (hq : 2 ≤ q)
    (route : ∀ i : Request m, (graph m u).Path (.source i) .root)
    (B : Finset ℕ)
    (hpaid : ∀ i (a : Fin (pathSize m u)), resourceEdge (.paid a) ∈ (route i).val.edges → a.val ∈ B) :
    (2 : ℚ) ^ u * m * (2 : ℚ) ^ m ≤
      (4 * (2 : ℚ) ^ u + m) * B.card +
      (2 * (2 : ℚ) ^ u) * (∑ i : Request m, demand q i * routeLength q (route i).val) := by
  classical
  let A := Finset.univ.filter fun i : Request m => ShortRoute i (route i)
  have hchoices : ∀ i : Request m, ∃ c : Choice u, ∃ right : Bool,
      ShortRoute i (route i) → (witness i c right).edges ⊆ B := by
    intro i
    by_cases hs : ShortRoute i (route i)
    · obtain ⟨c, right, hw⟩ := path_forces_witness i (route i) B hs.1 hs.2 (hpaid i)
      exact ⟨c, right, fun _ => hw⟩
    · exact ⟨⟨0, by positivity⟩, false, fun h => False.elim (hs h)⟩
  choose choice right hw using hchoices
  have hbuy := selected_request_charge A choice right B
    (fun i hi => hw i (Finset.mem_filter.mp hi).2)
  have hbuyQ : (2 * (2 : ℚ) ^ u) * (∑ i ∈ A, (halfWidth i : ℚ)) ≤
      (4 * (2 : ℚ) ^ u + m) * (B.card : ℚ) := by exact_mod_cast hbuy
  have hweight : (∑ i : Request m, (halfWidth i : ℚ)) ≤
      (∑ i ∈ A, (halfWidth i : ℚ)) +
      (∑ i : Request m, demand q i * routeLength q (route i).val) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hr : 0 ≤ demand q i * routeLength q (route i).val :=
      mul_nonneg (demand_pos (by omega) i).le (routeLength_nonneg q _)
    by_cases hs : ShortRoute i (route i)
    · simp only [hs, ite_true]
      linarith
    · simp only [hs, ite_false, zero_add]
      exact long_route_rental hq i (route i) hs
  rw [total_weight_rat] at hweight
  have hp : (0 : ℚ) ≤ 2 * 2 ^ u := by positivity
  have hmul := mul_le_mul_of_nonneg_left hweight hp
  nlinarith

end BuyAtBulkTight.LowerBound.EdgeGap
