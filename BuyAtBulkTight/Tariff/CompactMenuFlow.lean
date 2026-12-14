import BuyAtBulk.Model.CompactFlowReverse
import BuyAtBulk.Model.RationalLP.Vertices

/-! Compact node-split flows with finite affine options. The unknown flow
coordinates are node throughputs and directed transport arcs, rather than
paths. Removing a circulation scales option usages down proportionally;
this preserves the local throughput equations and cannot increase any
nonnegative affine menu objective. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.CompactMenu
open BuyAtBulk
open scoped BigOperators

variable {V : Type} [Fintype V] {G : SimpleGraph V} {h : ℕ}
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

structure Data (G : SimpleGraph V) (h : ℕ) where
  source : Fin h → V
  target : Fin h → V
  demand : Fin h → ℚ
  demand_pos : ∀ i, 0 < demand i

structure Solution (D : Data G h) (A : V → Type) [∀ v, Fintype (A v)] where
  opening : (v : V) → A v → ℚ
  usage : Fin h → (v : V) → A v → ℚ
  node : Fin h → V → ℚ
  transport : Fin h → V → V → ℚ
  opening_nonneg : ∀ v a, 0 ≤ opening v a
  opening_total : ∀ v, ∑ a, opening v a ≤ 1
  usage_nonneg : ∀ i v a, 0 ≤ usage i v a
  capacity : ∀ i v a, usage i v a ≤ opening v a
  throughput : ∀ i v, (∑ a, usage i v a) = node i v
  transport_nonneg : ∀ i u v, 0 ≤ transport i u v
  transport_nonedge : ∀ i u v, ¬G.Adj u v → transport i u v = 0
  incoming_balance : ∀ i v, node i v - ∑ u, transport i u v =
    if D.source i = v then 1 else 0
  outgoing_balance : ∀ i v, (∑ u, transport i v u) - node i v =
    -(if D.target i = v then 1 else 0)

structure PathSolution (D : Data G h) (A : V → Type) [∀ v, Fintype (A v)] where
  opening : (v : V) → A v → ℚ
  usage : Fin h → (v : V) → A v → ℚ
  flow : (i : Fin h) → G.Path (D.source i) (D.target i) → ℚ
  opening_nonneg : ∀ v a, 0 ≤ opening v a
  opening_total : ∀ v, ∑ a, opening v a ≤ 1
  usage_nonneg : ∀ i v a, 0 ≤ usage i v a
  capacity : ∀ i v a, usage i v a ≤ opening v a
  flow_nonneg : ∀ i p, 0 ≤ flow i p
  flow_unit : ∀ i, ∑ p, flow i p = 1
  throughput : ∀ i v, (∑ a, usage i v a) =
    ∑ p, if v ∈ p.val.support then flow i p else 0

variable {D : Data G h} {A : V → Type} [∀ v, Fintype (A v)]

namespace Solution
variable (S : Solution D A)

def cost (buying rental : (v : V) → A v → ℚ) : ℚ :=
  ∑ v, ∑ a, (buying v a * S.opening v a +
    rental v a * ∑ i, D.demand i * S.usage i v a)

theorem node_nonneg (i : Fin h) (v : V) : 0 ≤ S.node i v := by
  rw [← S.throughput i v]
  exact Finset.sum_nonneg (fun a _ => S.usage_nonneg i v a)

theorem node_le_opening (i : Fin h) (v : V) : S.node i v ≤ ∑ a, S.opening v a := by
  rw [← S.throughput i v]
  exact Finset.sum_le_sum (fun a _ => S.capacity i v a)

theorem node_le_one (i : Fin h) (v : V) : S.node i v ≤ 1 :=
  (S.node_le_opening i v).trans (S.opening_total v)

/-- The zero-cost adapter is used only for flow decomposition. The actual
menu objective remains `cost`, with the original option coefficients. -/
def toCompact : BuyAtBulk.CompactFlow.Solution G h where
  source := D.source
  target := D.target
  buying := fun _ => 0
  physical := fun _ => 0
  demand := D.demand
  opening v := ∑ a, S.opening v a
  node := S.node
  transport := S.transport
  buying_nonneg := fun _ => le_rfl
  physical_nonneg := fun _ => le_rfl
  demand_pos := D.demand_pos
  opening_bounds v := ⟨Finset.sum_nonneg (fun a _ => S.opening_nonneg v a), S.opening_total v⟩
  node_nonneg := S.node_nonneg
  transport_nonneg := S.transport_nonneg
  transport_nonedge := S.transport_nonedge
  capacity := S.node_le_opening
  incoming_balance := S.incoming_balance
  outgoing_balance := S.outgoing_balance
  source_buying := fun _ => rfl
  source_physical := fun _ => rfl
  target_buying := fun _ => rfl
  target_physical := fun _ => rfl

def pathThroughput (i : Fin h) (v : V) : ℚ :=
  ∑ p, if v ∈ p.val.support then S.toCompact.pathFlow i p else 0

theorem pathThroughput_nonneg (i : Fin h) (v : V) : 0 ≤ S.pathThroughput i v := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact S.toCompact.pathFlow_nonneg i p
  · exact le_rfl

theorem pathThroughput_le (i : Fin h) (v : V) : S.pathThroughput i v ≤ S.node i v :=
  S.toCompact.pathFlow_nodes_le i v

def retainedFraction (i : Fin h) (v : V) : ℚ := S.pathThroughput i v / S.node i v

theorem retainedFraction_bounds (i : Fin h) (v : V) :
    0 ≤ S.retainedFraction i v ∧ S.retainedFraction i v ≤ 1 := by
  refine ⟨div_nonneg (S.pathThroughput_nonneg i v) (S.node_nonneg i v), ?_⟩
  by_cases zero : S.node i v = 0
  · simp [retainedFraction, zero]
  · exact (div_le_one₀ (lt_of_le_of_ne (S.node_nonneg i v) (Ne.symm zero))).mpr
      (S.pathThroughput_le i v)

def retainedUsage (i : Fin h) (v : V) (a : A v) : ℚ :=
  S.usage i v a * S.retainedFraction i v

theorem retainedUsage_nonneg (i : Fin h) (v : V) (a : A v) :
    0 ≤ S.retainedUsage i v a :=
  mul_nonneg (S.usage_nonneg i v a) (S.retainedFraction_bounds i v).1

theorem retainedUsage_le (i : Fin h) (v : V) (a : A v) :
    S.retainedUsage i v a ≤ S.usage i v a := by
  exact mul_le_of_le_one_right (S.usage_nonneg i v a) (S.retainedFraction_bounds i v).2

theorem retainedUsage_total (i : Fin h) (v : V) :
    (∑ a, S.retainedUsage i v a) = S.pathThroughput i v := by
  simp only [retainedUsage, ← Finset.sum_mul, S.throughput, retainedFraction]
  by_cases zero : S.node i v = 0
  · have hz : S.pathThroughput i v = 0 :=
      le_antisymm (by simpa only [zero] using S.pathThroughput_le i v)
        (S.pathThroughput_nonneg i v)
    simp [zero, hz]
  · field_simp

def toPath : PathSolution D A where
  opening := S.opening
  usage := S.retainedUsage
  flow := S.toCompact.pathFlow
  opening_nonneg := S.opening_nonneg
  opening_total := S.opening_total
  usage_nonneg := S.retainedUsage_nonneg
  capacity i v a := (S.retainedUsage_le i v a).trans (S.capacity i v a)
  flow_nonneg := S.toCompact.pathFlow_nonneg
  flow_unit := S.toCompact.pathFlow_unit
  throughput := S.retainedUsage_total

end Solution

namespace PathSolution
variable (S : PathSolution D A)

def cost (buying rental : (v : V) → A v → ℚ) : ℚ :=
  ∑ v, ∑ a, (buying v a * S.opening v a +
    rental v a * ∑ i, D.demand i * S.usage i v a)

def toNodeLP : UpperBound.NodeLP G h where
  source := D.source
  target := D.target
  buying := fun _ => 0
  physical := fun _ => 0
  demand := D.demand
  opening v := ∑ a, S.opening v a
  flow := S.flow
  buying_nonneg := fun _ => le_rfl
  physical_nonneg := fun _ => le_rfl
  demand_pos := D.demand_pos
  opening_bounds v := ⟨Finset.sum_nonneg (fun a _ => S.opening_nonneg v a), S.opening_total v⟩
  flow_nonneg := S.flow_nonneg
  unit := S.flow_unit
  capacity i v := by
    rw [← S.throughput i v]
    exact Finset.sum_le_sum (fun a _ => S.capacity i v a)
  source_buying := fun _ => rfl
  source_physical := fun _ => rfl
  target_buying := fun _ => rfl
  target_physical := fun _ => rfl

def toCompact : Solution D A where
  opening := S.opening
  usage := S.usage
  node := S.toNodeLP.toCompact.node
  transport := S.toNodeLP.toCompact.transport
  opening_nonneg := S.opening_nonneg
  opening_total := S.opening_total
  usage_nonneg := S.usage_nonneg
  capacity := S.capacity
  throughput i v := by
    change (∑ a, S.usage i v a) = S.toNodeLP.compactNode i v
    rw [S.toNodeLP.compactNode_eq]
    exact S.throughput i v
  transport_nonneg := S.toNodeLP.toCompact.transport_nonneg
  transport_nonedge := S.toNodeLP.toCompact.transport_nonedge
  incoming_balance := S.toNodeLP.toCompact.incoming_balance
  outgoing_balance := S.toNodeLP.toCompact.outgoing_balance

theorem toCompact_cost (buying rental : (v : V) → A v → ℚ) :
    S.toCompact.cost buying rental = S.cost buying rental := rfl

end PathSolution

theorem Solution.toPath_cost_le (S : Solution D A)
    (buying rental : (v : V) → A v → ℚ) (rental_nonneg : ∀ v a, 0 ≤ rental v a) :
    S.toPath.cost buying rental ≤ S.cost buying rental := by
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro a _
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (rental_nonneg v a)
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (S.retainedUsage_le i v a) (D.demand_pos i).le

end BuyAtBulkTight.Tariff.CompactMenu

#print axioms BuyAtBulkTight.Tariff.CompactMenu.PathSolution.toCompact_cost
#print axioms BuyAtBulkTight.Tariff.CompactMenu.Solution.toPath_cost_le
