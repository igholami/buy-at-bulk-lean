import BuyAtBulkTight.Tradeoff.BatchSupport

set_option autoImplicit false

/-! The actual ordinary-cluster sweep with several surviving packets. -/
namespace BuyAtBulkTight.Tradeoff
open Spanner
open scoped BigOperators
universe u v w z

structure BatchRule {Vertex : Type u} {Link : Type v} (links : LinkSystem Vertex Link)
    {n : ℕ} (plans : LayerPlans links n) (threshold : ℝ) (Label : Type w) (cap : ℝ) where
  cap_nonneg : 0 ≤ cap
  meet : ∀ cluster : Fin n, List (PlannedArrival links plans threshold Label cluster) →
    List (PacketOnPlan links plans threshold Label cluster)
  tokens : ∀ cluster incoming,
    ((meet cluster incoming).map (fun packet => packet.packet.tokens)).sum =
      (incoming.map (fun packet => packet.packet.tokens)).sum
  supported : ∀ cluster incoming selected,
    (∀ packet ∈ incoming, packet.UsesOnly selected) →
    ∀ packet ∈ meet cluster incoming, packet.packet.UsesOnly selected
  size : ∀ cluster incoming, ((meet cluster incoming).length : ℝ) ≤ cap

namespace BatchRule
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n}
  {threshold cap : ℝ} (rule : BatchRule links plans threshold Label cap)

def clear (state : SweepState links plans threshold Label) (cluster : Fin n) :
    SweepState links plans threshold Label :=
  { state with pending := Function.update state.pending cluster [] }

noncomputable def step (state : SweepState links plans threshold Label) (cluster : Fin n) :
    SweepState links plans threshold Label :=
  BatchForward.forwardAll (clear state cluster) (rule.meet cluster (state.pending cluster))

noncomputable def run (initial : SweepState links plans threshold Label) : ℕ →
    SweepState links plans threshold Label
  | 0 => initial
  | k+1 => if inside : k < n then rule.step (run initial k) ⟨k,inside⟩ else run initial k

theorem step_selected_mono (state : SweepState links plans threshold Label)
    (cluster : Fin n) (base : Finset Link) :
    state.selected base ⊆ (rule.step state cluster).selected base :=
  BatchForward.forwardAll_selected_mono (clear state cluster) _ base

theorem step_pending_low (state : SweepState links plans threshold Label)
    (cluster i : Fin n) (low : i ≤ cluster) :
    (rule.step state cluster).pending i = if i = cluster then [] else state.pending i := by
  classical
  unfold step
  rw [BatchForward.forwardAll_pending_low _ _ i low]
  by_cases same : i = cluster
  · subst i; simp [clear]
  · simp [clear, Function.update_of_ne same, same]

theorem step_cleared (state : SweepState links plans threshold Label) (cluster : Fin n)
    (cleared : state.ClearedBefore cluster.val) :
    (rule.step state cluster).ClearedBefore (cluster.val+1) := by
  intro i earlier
  have low : i ≤ cluster := Nat.lt_succ_iff.mp earlier
  rw [rule.step_pending_low state cluster i low]
  split_ifs with same
  · rfl
  · exact cleared i (lt_of_le_of_ne low (fun equal => same (Fin.ext equal)))

theorem run_cleared (initial : SweepState links plans threshold Label) (k : ℕ) :
    (rule.run initial k).ClearedBefore k := by
  induction k with
  | zero => intro i earlier; omega
  | succ k ih =>
    by_cases inside : k < n
    · simpa only [run, dite_eq_left inside] using rule.step_cleared (rule.run initial k) ⟨k,inside⟩ ih
    · intro i earlier
      simp only [run, dite_eq_right inside]
      exact ih i (lt_of_lt_of_le i.isLt (Nat.le_of_not_gt inside))

theorem run_finished (initial : SweepState links plans threshold Label) (cluster : Fin n) :
    (rule.run initial n).pending cluster = [] := rule.run_cleared initial n cluster cluster.isLt

theorem step_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (meet_value : ∀ cluster incoming,
      ((rule.meet cluster incoming).map (fun packet => value packet.packet)).sum =
        (incoming.map (fun packet => value packet.packet)).sum)
    (state : SweepState links plans threshold Label) (cluster : Fin n) :
    (rule.step state cluster).measure value = state.measure value := by
  have conservation := SweepState.pendingMeasure_clear value state.pending cluster
  rw [step, BatchForward.forwardAll_measure, meet_value]
  change ((state.pending cluster).map (fun packet => value packet.packet)).sum +
      (SweepState.pendingMeasure value (Function.update state.pending cluster []) +
        (state.finished.map (fun incoming => value incoming.2.packet)).sum) = _
  rw [← add_assoc, add_comm _ (SweepState.pendingMeasure value _), conservation]
  rfl

theorem run_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (meet_value : ∀ cluster incoming,
      ((rule.meet cluster incoming).map (fun packet => value packet.packet)).sum =
        (incoming.map (fun packet => value packet.packet)).sum)
    (initial : SweepState links plans threshold Label) (k : ℕ) :
    (rule.run initial k).measure value = initial.measure value := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run]
    split_ifs
    · exact (rule.step_measure value meet_value _ _).trans ih
    · exact ih

theorem run_tokens (initial : SweepState links plans threshold Label) (k : ℕ) :
    (rule.run initial k).tokens = initial.tokens :=
  rule.run_measure RoutedPacket.tokens rule.tokens initial k

theorem finished_tokens (initial : SweepState links plans threshold Label) :
    ((rule.run initial n).finished.map (fun incoming => incoming.2.packet.tokens)).sum = initial.tokens := by
  have conserved := rule.run_tokens initial n
  simpa only [SweepState.tokens, SweepState.measure, rule.run_finished,
    List.map_nil, List.sum_nil, Finset.sum_const_zero, zero_add] using conserved

theorem every_token_exits (initial : SweepState links plans threshold Label)
    (token : Label × Vertex × ℝ) (original : token ∈ initial.tokens) :
    ∃ incoming ∈ (rule.run initial n).finished, ∃ terminal, incoming.2.packet.token terminal = token := by
  apply (SweepState.mem_finishedTokens _ token).mp
  rw [rule.finished_tokens]
  exact original

theorem step_spent_le (state : SweepState links plans threshold Label) (cluster : Fin n) :
    (rule.step state cluster).spent ≤ state.spent + cap*plans.activity cluster := by
  apply (BatchForward.forwardAll_spent_le (clear state cluster) _).trans
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (rule.size cluster (state.pending cluster)) (plans.activity_nonneg cluster))

theorem run_spent_le (initial : SweepState links plans threshold Label) (k : ℕ) :
    (rule.run initial k).spent ≤ initial.spent +
      cap*(∑ i ∈ Finset.range k, SweepState.activityAt (plans := plans) i) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases inside : k < n
    · have increment := rule.step_spent_le (rule.run initial k) ⟨k,inside⟩
      simp only [run, dite_eq_left inside, SweepState.activityAt, dite_eq_left inside]
      apply increment.trans
      have h := add_le_add ih (le_refl (cap*plans.activity ⟨k,inside⟩))
      simpa only [mul_add, add_assoc, SweepState.activityAt] using h
    · simpa [run, inside, SweepState.activityAt] using ih

theorem run_budget (initial : SweepState links plans threshold Label) :
    (rule.run initial n).spent ≤ initial.spent + cap*(∑ cluster : Fin n, plans.activity cluster) := by
  have bound := rule.run_spent_le initial n
  rw [Finset.sum_range] at bound
  simpa [SweepState.activityAt] using bound

theorem additional_cost_le (initial : SweepState links plans threshold Label)
    (unpaid : initial.purchases = []) (base : Finset Link) :
    (rule.run initial n).additionalCost base ≤ cap*(∑ cluster : Fin n, plans.activity cluster) := by
  apply ((rule.run initial n).selected_additional_cost_le base).trans
  simpa [SweepState.spent, unpaid] using rule.run_budget initial

theorem step_usesOnly (state : SweepState links plans threshold Label) (cluster : Fin n)
    (base : Finset Link) (exits : plans.preselected ⊆ base) (supported : state.UsesOnly base) :
    (rule.step state cluster).UsesOnly base := by
  classical
  have cleared_good : (clear state cluster).UsesOnly base :=
    ⟨BatchForward.queue_all_update
      (fun (i : Fin n) (incoming : PlannedArrival links plans threshold Label i) =>
        incoming.UsesOnly (state.selected base)) state.pending cluster [] supported.1 (by simp), supported.2⟩
  exact BatchForward.forwardAll_usesOnly (clear state cluster) _ base exits cleared_good
    (rule.supported cluster (state.pending cluster) (state.selected base) (supported.1 cluster))

theorem run_usesOnly (initial : SweepState links plans threshold Label)
    (base : Finset Link) (exits : plans.preselected ⊆ base) (supported : initial.UsesOnly base)
    (k : ℕ) : (rule.run initial k).UsesOnly base := by
  induction k with
  | zero => exact supported
  | succ k ih =>
    simp only [run]
    split_ifs
    · exact rule.step_usesOnly _ _ base exits ih
    · exact ih

theorem step_all
    (pendingPred : ∀ cluster, PlannedArrival links plans threshold Label cluster → Prop)
    (finishedPred : ExitedPacket links plans threshold Label → Prop)
    (advance_good : ∀ cluster incoming,
      (∀ packet ∈ incoming, pendingPred cluster packet) →
      ∀ packet ∈ rule.meet cluster incoming, ∀ next, pendingPred _ (packet.advance next))
    (exit_good : ∀ cluster incoming,
      (∀ packet ∈ incoming, pendingPred cluster packet) →
      ∀ packet ∈ rule.meet cluster incoming, ∀ last, finishedPred ⟨packet.plan,packet.exit last⟩)
    (state : SweepState links plans threshold Label) (cluster : Fin n)
    (good : state.All pendingPred finishedPred) :
    (rule.step state cluster).All pendingPred finishedPred := by
  have cleared_good : (clear state cluster).All pendingPred finishedPred :=
    ⟨BatchForward.queue_all_update pendingPred state.pending cluster [] good.1 (by simp), good.2⟩
  exact BatchForward.forwardAll_all pendingPred finishedPred (clear state cluster) _ cleared_good
    (advance_good cluster (state.pending cluster) (good.1 cluster))
    (exit_good cluster (state.pending cluster) (good.1 cluster))

theorem run_all
    (pendingPred : ∀ cluster, PlannedArrival links plans threshold Label cluster → Prop)
    (finishedPred : ExitedPacket links plans threshold Label → Prop)
    (advance_good : ∀ cluster incoming,
      (∀ packet ∈ incoming, pendingPred cluster packet) →
      ∀ packet ∈ rule.meet cluster incoming, ∀ next, pendingPred _ (packet.advance next))
    (exit_good : ∀ cluster incoming,
      (∀ packet ∈ incoming, pendingPred cluster packet) →
      ∀ packet ∈ rule.meet cluster incoming, ∀ last, finishedPred ⟨packet.plan,packet.exit last⟩)
    (initial : SweepState links plans threshold Label)
    (good : initial.All pendingPred finishedPred) (k : ℕ) :
    (rule.run initial k).All pendingPred finishedPred := by
  induction k with
  | zero => exact good
  | succ k ih =>
    simp only [run]
    split_ifs
    · exact rule.step_all pendingPred finishedPred advance_good exit_good _ _ ih
    · exact ih

theorem run_packet_property (P : RoutedPacket links threshold Label → Prop)
    (meet_good : ∀ cluster incoming,
      (∀ packet ∈ incoming, P packet.packet) →
      ∀ packet ∈ rule.meet cluster incoming, P packet.packet)
    (initial : SweepState links plans threshold Label)
    (good : initial.All (fun _ incoming => P incoming.packet) (fun incoming => P incoming.2.packet))
    (k : ℕ) : (rule.run initial k).All
      (fun _ incoming => P incoming.packet) (fun incoming => P incoming.2.packet) := by
  apply rule.run_all _ _ ?_ ?_ initial good k
  · intro cluster incoming good packet member next
    exact meet_good cluster incoming good packet member
  · intro cluster incoming good packet member last
    exact meet_good cluster incoming good packet member

theorem run_purchase_property (P : Link → Prop)
    (shortcuts : ∀ cluster (packet : PacketOnPlan links plans threshold Label cluster), P packet.chosenLink)
    (initial : SweepState links plans threshold Label)
    (good : ∀ purchase ∈ initial.purchases, P purchase.2) (k : ℕ) :
    ∀ purchase ∈ (rule.run initial k).purchases, P purchase.2 := by
  induction k with
  | zero => exact good
  | succ k ih =>
    simp only [run]
    split_ifs
    · exact BatchForward.forwardAll_purchase_property P (clear (rule.run initial k) _) _ ih
        (fun packet _ => shortcuts _ packet)
    · exact ih

theorem run_selected_property (P : Link → Prop)
    (shortcuts : ∀ cluster (packet : PacketOnPlan links plans threshold Label cluster), P packet.chosenLink)
    (initial : SweepState links plans threshold Label)
    (good : ∀ purchase ∈ initial.purchases, P purchase.2)
    (base : Finset Link) (base_good : ∀ link ∈ base, P link) (k : ℕ) :
    ∀ link ∈ (rule.run initial k).selected base, P link := by
  classical
  intro link member
  rcases Finset.mem_union.mp member with old | bought
  · exact base_good link old
  · obtain ⟨purchase,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp bought)
    exact rule.run_purchase_property P shortcuts initial good k purchase hp

#print axioms run_tokens
#print axioms run_budget
#print axioms run_usesOnly
#print axioms run_all

end BatchRule
end BuyAtBulkTight.Tradeoff
