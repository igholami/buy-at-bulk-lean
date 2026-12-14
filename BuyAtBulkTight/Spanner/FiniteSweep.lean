import BuyAtBulkTight.Spanner.PacketSweep
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false

/-!
# The finite ordinary-cluster queue

The algorithm visits each ordinary cluster once, in its given increasing
order. All arrivals at that cluster are merged, one affordable concrete
shortcut is purchased, and the result is sent to a strictly later cluster
or to an exit. No mass is reinitialized. The state retains complete routing
histories, the exact original-token multiset, and the purchased link IDs.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v w z

structure SweepState {Vertex : Type u} {Link : Type v} (links : LinkSystem Vertex Link)
    {n : ℕ} (plans : LayerPlans links n) (threshold : ℝ) (Label : Type w) where
  pending : (cluster : Fin n) → List (PlannedArrival links plans threshold Label cluster)
  finished : List (ExitedPacket links plans threshold Label)
  purchases : List (Fin n × Link)

namespace SweepState
variable {Vertex : Type u} {Link : Type v} {Label : Type w}
  {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n} {threshold : ℝ}

def incomingFamily {cluster : Fin n}
    (head : PlannedArrival links plans threshold Label cluster)
    (tail : List (PlannedArrival links plans threshold Label cluster)) :
    Fin (tail.length + 1) → PlannedArrival links plans threshold Label cluster :=
  Fin.cases head (fun i => tail.get i)

noncomputable def step (state : SweepState links plans threshold Label) (cluster : Fin n) :
    SweepState links plans threshold Label := by
  classical
  exact match state.pending cluster with
  | [] => state
  | head :: tail =>
    let packet := PlannedArrival.merge (incomingFamily head tail)
    let cleared := Function.update state.pending cluster []
    if next : packet.current.val + 1 < plans.length packet.plan + 1 then
      let target := plans.step packet.plan ⟨packet.current.val + 1, next⟩
      { pending := Function.update cleared target (packet.advance next :: cleared target)
        finished := state.finished
        purchases := (cluster, packet.chosenLink) :: state.purchases }
    else
      { pending := cleared
        finished := ⟨packet.plan, packet.exit next⟩ :: state.finished
        purchases := (cluster, packet.chosenLink) :: state.purchases }

noncomputable def run (initial : SweepState links plans threshold Label) : ℕ →
    SweepState links plans threshold Label
  | 0 => initial
  | k + 1 => if inside : k < n then (run initial k).step ⟨k, inside⟩ else run initial k

noncomputable def selected (state : SweepState links plans threshold Label)
    (base : Finset Link) : Finset Link := by
  classical
  exact base ∪ (state.purchases.map Prod.snd).toFinset

def spent (state : SweepState links plans threshold Label) : ℝ :=
  (state.purchases.map (fun purchase => plans.price purchase.2)).sum

def payers (state : SweepState links plans threshold Label) : List (Fin n) :=
  state.purchases.map Prod.fst

noncomputable def measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (state : SweepState links plans threshold Label) : M :=
  (∑ cluster, ((state.pending cluster).map (fun incoming => value incoming.packet)).sum) +
    (state.finished.map (fun incoming => value incoming.2.packet)).sum

noncomputable def tokens (state : SweepState links plans threshold Label) :
    Multiset (Label × Vertex × ℝ) := state.measure RoutedPacket.tokens

def UsesOnly (state : SweepState links plans threshold Label) (base : Finset Link) : Prop :=
  (∀ cluster, ∀ incoming ∈ state.pending cluster, incoming.UsesOnly (state.selected base)) ∧
  (∀ incoming ∈ state.finished, incoming.2.UsesOnly (state.selected base))

def ClearedBefore (state : SweepState links plans threshold Label) (k : ℕ) : Prop :=
  ∀ cluster, cluster.val < k → state.pending cluster = []

def PaidBefore (state : SweepState links plans threshold Label) (k : ℕ) : Prop :=
  ∀ cluster ∈ state.payers, cluster.val < k

private theorem sum_update_dependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} {M : Type*} [AddCommMonoid M]
    (f : ∀ i, A i → M) (g : ∀ i, A i) (index : ι) (new : A index) :
    (∑ i, f i (Function.update g index new i)) =
      f index new + ∑ i ∈ Finset.univ \ {index}, f i (g i) := by
  simp only [Function.apply_update]
  exact Finset.sum_update_of_mem (Finset.mem_univ index) (fun i => f i (g i)) (f index new)

private theorem sum_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommMonoid M] (f : ι → M) (index : ι) :
    (∑ i, f i) = f index + ∑ i ∈ Finset.univ \ {index}, f i :=
  Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ index) f

noncomputable def pendingMeasure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (queue : (cluster : Fin n) → List (PlannedArrival links plans threshold Label cluster)) : M :=
  ∑ cluster, ((queue cluster).map (fun incoming => value incoming.packet)).sum

theorem pendingMeasure_clear {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (queue : (cluster : Fin n) → List (PlannedArrival links plans threshold Label cluster))
    (cluster : Fin n) :
    pendingMeasure value (Function.update queue cluster []) +
      ((queue cluster).map (fun incoming => value incoming.packet)).sum =
        pendingMeasure value queue := by
  classical
  rw [pendingMeasure, sum_update_dependent
    (fun i (xs : List (PlannedArrival links plans threshold Label i)) =>
      (xs.map (fun incoming => value incoming.packet)).sum) queue cluster []]
  simp only [List.map_nil, List.sum_nil, zero_add]
  exact (add_comm _ _).trans
    (sum_split (fun i => ((queue i).map (fun incoming => value incoming.packet)).sum) cluster).symm

theorem pendingMeasure_push {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (queue : (cluster : Fin n) → List (PlannedArrival links plans threshold Label cluster))
    (cluster : Fin n) (incoming : PlannedArrival links plans threshold Label cluster) :
    pendingMeasure value (Function.update queue cluster (incoming :: queue cluster)) =
      value incoming.packet + pendingMeasure value queue := by
  classical
  rw [pendingMeasure, sum_update_dependent
    (fun i (xs : List (PlannedArrival links plans threshold Label i)) =>
      (xs.map (fun incoming => value incoming.packet)).sum) queue cluster (incoming :: queue cluster)]
  rw [pendingMeasure, sum_split _ cluster]
  simp [add_assoc]

theorem sum_incomingFamily {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M) {cluster : Fin n}
    (head : PlannedArrival links plans threshold Label cluster)
    (tail : List (PlannedArrival links plans threshold Label cluster)) :
    (∑ i, value (incomingFamily head tail i).packet) =
      ((head :: tail).map (fun incoming => value incoming.packet)).sum := by
  rw [Fin.sum_univ_succ]
  simp only [incomingFamily, Fin.cases_zero, Fin.cases_succ, List.map_cons, List.sum_cons]
  congr 1
  rw [← List.sum_ofFn]
  calc
    (List.ofFn (fun i => value (tail.get i).packet)).sum =
        ((List.ofFn (fun i => tail.get i)).map (fun incoming => value incoming.packet)).sum := by
      rw [List.map_ofFn]
      rfl
    _ = _ := by rw [List.ofFn_get]

theorem step_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (merge_value : ∀ {cluster : Fin n} {m : ℕ}
      (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster),
      value (PlannedArrival.merge incoming).packet = ∑ i, value (incoming i).packet)
    (state : SweepState links plans threshold Label) (cluster : Fin n) :
    (state.step cluster).measure value = state.measure value := by
  classical
  cases found : state.pending cluster with
  | nil => simp [step, found]
  | cons head tail =>
    let packet := PlannedArrival.merge (incomingFamily head tail)
    let cleared := Function.update state.pending cluster []
    have merged : value packet.packet =
        ((state.pending cluster).map (fun incoming => value incoming.packet)).sum := by
      rw [found]
      exact (merge_value _).trans (sum_incomingFamily value head tail)
    have conservation := pendingMeasure_clear value state.pending cluster
    by_cases next : packet.current.val + 1 < plans.length packet.plan + 1
    · dsimp only [packet] at next
      simp only [step, found, dite_eq_left next]
      change pendingMeasure value
        (Function.update cleared (plans.step packet.plan ⟨packet.current.val + 1, next⟩)
          (packet.advance next :: cleared (plans.step packet.plan ⟨packet.current.val + 1, next⟩))) +
        (state.finished.map (fun incoming => value incoming.2.packet)).sum = _
      rw [pendingMeasure_push]
      change value packet.packet + pendingMeasure value cleared + _ = _
      rw [merged, add_comm _ (pendingMeasure value cleared), conservation]
      rfl
    · dsimp only [packet] at next
      simp only [step, found, dite_eq_right next]
      change pendingMeasure value cleared +
        ((⟨packet.plan, packet.exit next⟩ :: state.finished).map
          (fun incoming : ExitedPacket links plans threshold Label => value incoming.2.packet)).sum = _
      simp only [List.map_cons, List.sum_cons, PacketOnPlan.exit]
      rw [← add_assoc, merged, conservation]
      rfl

theorem step_tokens (state : SweepState links plans threshold Label) (cluster : Fin n) :
    (state.step cluster).tokens = state.tokens :=
  step_measure RoutedPacket.tokens (fun incoming => PlannedArrival.merge_tokens incoming) state cluster

theorem run_tokens (initial : SweepState links plans threshold Label) (k : ℕ) :
    (initial.run k).tokens = initial.tokens := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [run]
      split_ifs
      · exact (step_tokens _ _).trans ih
      · exact ih

theorem incomingFamily_mem {cluster : Fin n}
    (head : PlannedArrival links plans threshold Label cluster)
    (tail : List (PlannedArrival links plans threshold Label cluster))
    (i : Fin (tail.length + 1)) : incomingFamily head tail i ∈ head :: tail := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [incomingFamily]
  · simp only [incomingFamily, Fin.cases_succ, List.mem_cons]
    exact Or.inr (List.get_mem tail j)

private theorem pending_update_supported
    (queue : (cluster : Fin n) → List (PlannedArrival links plans threshold Label cluster))
    (cluster : Fin n) (new : List (PlannedArrival links plans threshold Label cluster))
    (selected : Finset Link)
    (old_supported : ∀ i, ∀ incoming ∈ queue i, incoming.UsesOnly selected)
    (new_supported : ∀ incoming ∈ new, incoming.UsesOnly selected) :
    ∀ i, ∀ incoming ∈ Function.update queue cluster new i, incoming.UsesOnly selected := by
  intro i incoming member
  by_cases same : i = cluster
  · subst i
    exact new_supported incoming (by simpa using member)
  · exact old_supported i incoming (by simpa [Function.update_of_ne same] using member)

theorem step_selected_mono (state : SweepState links plans threshold Label)
    (cluster : Fin n) (base : Finset Link) :
    state.selected base ⊆ (state.step cluster).selected base := by
  classical
  cases found : state.pending cluster with
  | nil => simp [step, found]
  | cons head tail =>
      simp only [step, found]
      split_ifs <;> simp [selected, Finset.union_insert]

theorem step_usesOnly (state : SweepState links plans threshold Label) (cluster : Fin n)
    (base : Finset Link) (exits : plans.preselected ⊆ base) (supported : state.UsesOnly base) :
    (state.step cluster).UsesOnly base := by
  classical
  cases found : state.pending cluster with
  | nil => simpa [step, found] using supported
  | cons head tail =>
    let packet := PlannedArrival.merge (incomingFamily head tail)
    let cleared := Function.update state.pending cluster []
    let larger := insert packet.chosenLink (state.selected base)
    have subset : state.selected base ⊆ larger := Finset.subset_insert _ _
    have old_pending : ∀ i, ∀ incoming ∈ state.pending i, incoming.UsesOnly larger :=
      fun i incoming member => incoming.usesOnly_mono (supported.1 i incoming member) subset
    have old_finished : ∀ incoming ∈ state.finished, incoming.2.UsesOnly larger :=
      fun incoming member => incoming.2.usesOnly_mono (supported.2 incoming member) subset
    have cleared_supported : ∀ i, ∀ incoming ∈ cleared i, incoming.UsesOnly larger :=
      pending_update_supported state.pending cluster [] larger old_pending (by simp)
    have merged_old : packet.packet.UsesOnly (state.selected base) :=
      PlannedArrival.merge_usesOnly (incomingFamily head tail) (state.selected base)
        (fun i => supported.1 cluster _ (by rw [found]; exact incomingFamily_mem head tail i))
    have merged : packet.packet.UsesOnly larger := packet.packet.usesOnly_mono merged_old subset
    have bought : packet.chosenLink ∈ larger := Finset.mem_insert_self _ _
    have exits_larger : plans.preselected ⊆ larger :=
      exits.trans ((Finset.subset_union_left).trans subset)
    by_cases next : packet.current.val + 1 < plans.length packet.plan + 1
    · have arrival := packet.advance_usesOnly next larger merged bought
      have pending_support := pending_update_supported cleared
        (plans.step packet.plan ⟨packet.current.val + 1, next⟩)
        (packet.advance next :: cleared (plans.step packet.plan ⟨packet.current.val + 1, next⟩))
        larger cleared_supported (by
          intro incoming member
          rcases List.mem_cons.mp member with equal | member
          · subst incoming; exact arrival
          · exact cleared_supported _ incoming member)
      simpa [step, found, next, UsesOnly, selected, Finset.union_insert,
        packet, cleared, larger] using And.intro pending_support old_finished
    · have arrival := packet.exit_usesOnly next larger merged bought exits_larger
      have finished_support : ∀ incoming ∈
          (⟨packet.plan, packet.exit next⟩ :: state.finished),
          incoming.2.UsesOnly larger := by
        intro incoming member
        rcases List.mem_cons.mp member with equal | member
        · subst incoming; exact arrival
        · exact old_finished incoming member
      simpa [step, found, next, UsesOnly, selected, Finset.union_insert,
        packet, cleared, larger] using And.intro cleared_supported finished_support

theorem run_usesOnly (initial : SweepState links plans threshold Label)
    (base : Finset Link) (exits : plans.preselected ⊆ base) (supported : initial.UsesOnly base)
    (k : ℕ) : (initial.run k).UsesOnly base := by
  induction k with
  | zero => exact supported
  | succ k ih =>
      simp only [run]
      split_ifs
      · exact step_usesOnly _ _ base exits ih
      · exact ih

theorem step_pending_low (state : SweepState links plans threshold Label)
    (cluster i : Fin n) (low : i ≤ cluster) :
    (state.step cluster).pending i = if i = cluster then [] else state.pending i := by
  classical
  cases found : state.pending cluster with
  | nil =>
      by_cases same : i = cluster
      · subst i; simp [step, found]
      · simp [step, found, same]
  | cons head tail =>
    let packet := PlannedArrival.merge (incomingFamily head tail)
    by_cases next : packet.current.val + 1 < plans.length packet.plan + 1
    · have later := packet.advance_later next
      have different : i ≠ plans.step packet.plan ⟨packet.current.val + 1, next⟩ :=
        ne_of_lt (low.trans_lt later)
      simp [step, found, next, packet, Function.update_of_ne different]
      by_cases same : i = cluster
      · subst i; simp
      · simp [Function.update_of_ne same, same]
    · simp [step, found, next, packet]
      by_cases same : i = cluster
      · subst i; simp
      · simp [Function.update_of_ne same, same]

theorem step_cleared (state : SweepState links plans threshold Label) (cluster : Fin n)
    (cleared : state.ClearedBefore cluster.val) :
    (state.step cluster).ClearedBefore (cluster.val + 1) := by
  intro i earlier
  have low : i ≤ cluster := Nat.lt_succ_iff.mp earlier
  rw [step_pending_low state cluster i low]
  split_ifs with same
  · rfl
  · exact cleared i (lt_of_le_of_ne low (fun equal => same (Fin.ext equal)))

theorem run_cleared (initial : SweepState links plans threshold Label) (k : ℕ) :
    (initial.run k).ClearedBefore k := by
  induction k with
  | zero => intro i earlier; omega
  | succ k ih =>
      by_cases inside : k < n
      · simpa only [run, dite_eq_left inside] using step_cleared (initial.run k) ⟨k, inside⟩ ih
      · intro i earlier
        simp only [run, dite_eq_right inside]
        exact ih i (lt_of_lt_of_le i.isLt (Nat.le_of_not_gt inside))

theorem run_finished (initial : SweepState links plans threshold Label) (cluster : Fin n) :
    (initial.run n).pending cluster = [] := run_cleared initial n cluster cluster.isLt

theorem step_payers (state : SweepState links plans threshold Label) (cluster : Fin n) :
    (state.step cluster).payers =
      if (state.pending cluster).isEmpty then state.payers else cluster :: state.payers := by
  classical
  cases found : state.pending cluster with
  | nil => simp [step, found]
  | cons head tail =>
      simp only [step, found, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      split_ifs <;> rfl

theorem step_spent_le (state : SweepState links plans threshold Label) (cluster : Fin n) :
    (state.step cluster).spent ≤ state.spent + plans.activity cluster := by
  classical
  cases found : state.pending cluster with
  | nil => simpa [step, found] using
      le_add_of_nonneg_right (a := state.spent) (plans.activity_nonneg cluster)
  | cons head tail =>
    have affordable := (PlannedArrival.merge (incomingFamily head tail)).chosenLink_affordable
    simp only [step, found]
    split_ifs <;> simpa [spent, add_comm] using add_le_add_right affordable state.spent

noncomputable def activityAt (k : ℕ) : ℝ :=
  if inside : k < n then plans.activity ⟨k, inside⟩ else 0

theorem run_spent_le (initial : SweepState links plans threshold Label) (k : ℕ) :
    (initial.run k).spent ≤ initial.spent + ∑ i ∈ Finset.range k, activityAt (plans := plans) i := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases inside : k < n
    · have increment := step_spent_le (initial.run k) ⟨k, inside⟩
      simp only [run, dite_eq_left inside, activityAt, dite_eq_left inside]
      have upper := add_le_add ih (le_refl (plans.activity ⟨k, inside⟩))
      exact increment.trans (by simpa only [add_assoc, activityAt] using upper)
    · simpa [run, inside, activityAt] using ih

theorem run_paid_before (initial : SweepState links plans threshold Label)
    (unpaid : initial.purchases = []) (k : ℕ) : (initial.run k).PaidBefore k := by
  induction k with
  | zero => simp [PaidBefore, run, payers, unpaid]
  | succ k ih =>
    intro cluster member
    by_cases inside : k < n
    · simp only [run, dite_eq_left inside, step_payers] at member
      split_ifs at member
      · exact (ih cluster member).trans (Nat.lt_succ_self k)
      · rcases List.mem_cons.mp member with equal | member
        · subst cluster; exact Nat.lt_succ_self k
        · exact (ih cluster member).trans (Nat.lt_succ_self k)
    · simp only [run, dite_eq_right inside] at member
      exact (ih cluster member).trans (Nat.lt_succ_self k)

theorem run_payers_nodup (initial : SweepState links plans threshold Label)
    (unpaid : initial.purchases = []) (k : ℕ) : (initial.run k).payers.Nodup := by
  induction k with
  | zero => simp [run, payers, unpaid]
  | succ k ih =>
    by_cases inside : k < n
    · simp only [run, dite_eq_left inside, step_payers]
      split_ifs
      · exact ih
      · refine List.nodup_cons.mpr ⟨?_, ih⟩
        intro member
        exact (Nat.lt_irrefl k) (run_paid_before initial unpaid k ⟨k, inside⟩ member)
    · simpa only [run, dite_eq_right inside] using ih

theorem run_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (merge_value : ∀ {cluster : Fin n} {m : ℕ}
      (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster),
      value (PlannedArrival.merge incoming).packet = ∑ i, value (incoming i).packet)
    (initial : SweepState links plans threshold Label) (k : ℕ) :
    (initial.run k).measure value = initial.measure value := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [run]
      split_ifs
      · exact (step_measure value @merge_value _ _).trans ih
      · exact ih

theorem run_budget (initial : SweepState links plans threshold Label) :
    (initial.run n).spent ≤ initial.spent + ∑ cluster : Fin n, plans.activity cluster := by
  have bound := run_spent_le initial n
  rw [Finset.sum_range] at bound
  simpa [activityAt] using bound

theorem finished_measure {M : Type z} [AddCommMonoid M]
    (value : RoutedPacket links threshold Label → M)
    (merge_value : ∀ {cluster : Fin n} {m : ℕ}
      (incoming : Fin (m + 1) → PlannedArrival links plans threshold Label cluster),
      value (PlannedArrival.merge incoming).packet = ∑ i, value (incoming i).packet)
    (initial : SweepState links plans threshold Label) :
    ((initial.run n).finished.map (fun incoming => value incoming.2.packet)).sum =
      initial.measure value := by
  have preserved := run_measure value @merge_value initial n
  simpa only [measure, run_finished, List.map_nil, List.sum_nil,
    Finset.sum_const_zero, zero_add] using preserved

theorem finished_tokens (initial : SweepState links plans threshold Label) :
    ((initial.run n).finished.map (fun incoming => incoming.2.packet.tokens)).sum = initial.tokens :=
  finished_measure RoutedPacket.tokens (fun incoming => PlannedArrival.merge_tokens incoming) initial

theorem mem_finishedTokens (finished : List (ExitedPacket links plans threshold Label))
    (token : Label × Vertex × ℝ) :
    token ∈ (finished.map (fun incoming => incoming.2.packet.tokens)).sum ↔
      ∃ incoming ∈ finished, ∃ terminal, incoming.2.packet.token terminal = token := by
  induction finished with
  | nil => simp
  | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons, Multiset.mem_add, RoutedPacket.mem_tokens, ih,
        List.mem_cons, exists_eq_or_imp]

theorem every_token_exits (initial : SweepState links plans threshold Label)
    (token : Label × Vertex × ℝ) (original : token ∈ initial.tokens) :
    ∃ incoming ∈ (initial.run n).finished, ∃ terminal, incoming.2.packet.token terminal = token := by
  apply (mem_finishedTokens _ token).mp
  rw [finished_tokens]
  exact original

private theorem sum_toFinset_le {α : Type*} [DecidableEq α] (price : α → ℝ) (nonneg : ∀ a, 0 ≤ price a)
    (items : List α) : (∑ a ∈ items.toFinset, price a) ≤ (items.map price).sum := by
  classical
  induction items with
  | nil => simp
  | cons head tail ih =>
    by_cases repeated : head ∈ tail.toFinset
    · simpa only [List.toFinset_cons, Finset.insert_eq_of_mem repeated,
        List.map_cons, List.sum_cons] using ih.trans (le_add_of_nonneg_left (nonneg head))
    · simpa only [List.toFinset_cons, Finset.sum_insert repeated,
        List.map_cons, List.sum_cons] using add_le_add (le_refl (price head)) ih

noncomputable def additionalCost (state : SweepState links plans threshold Label)
    (base : Finset Link) : ℝ := by
  classical
  exact ∑ link ∈ state.selected base \ base, plans.price link

theorem selected_additional_cost_le (state : SweepState links plans threshold Label)
    (base : Finset Link) : state.additionalCost base ≤ state.spent := by
  classical
  unfold additionalCost
  have contained : state.selected base \ base ⊆ (state.purchases.map Prod.snd).toFinset := by
    intro link member
    have pair := Finset.mem_sdiff.mp member
    exact (Finset.mem_union.mp pair.1).resolve_left pair.2
  calc
    _ ≤ ∑ link ∈ (state.purchases.map Prod.snd).toFinset, plans.price link :=
      Finset.sum_le_sum_of_subset_of_nonneg contained (fun link _ _ => plans.price_nonneg link)
    _ ≤ ((state.purchases.map Prod.snd).map plans.price).sum :=
      sum_toFinset_le plans.price plans.price_nonneg _
    _ = state.spent := by simp [spent, List.map_map, Function.comp_def]

end SweepState
end BuyAtBulkTight.Spanner
