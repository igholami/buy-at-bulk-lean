import BuyAtBulkTight.Tariff.MenuOptionExtension
import BuyAtBulkTight.Tariff.GlobalMenuLP
import BuyAtBulkTight.Rounding.GraphInput
import BuyAtBulk.Model.NodeReduction.NodeLPReverse

/-! Exact transport of a feasible original graph/menu solution to the
polynomial-size compact menu LP. A shared option alphabet duplicates local
options and gives one free option to unassigned subdivision vertices. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphCompactMenu
open BuyAtBulk BuyAtBulk.NodeReduction
open BuyAtBulkTight.Rounding.GraphBridge MenuOptionExtension
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable (D : GraphData) {A : Fin D.resourceCount → Type} [∀ a, Fintype (A a)]
local instance : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

def data : CompactMenu.Data (NodeReduction.graph D) D.requestCount where
  source i := .leaf i false
  target i := .leaf i true
  demand := D.demand
  demand_pos := D.demand_pos

abbrev Options (A : Fin D.resourceCount → Type) (_v : NodeReduction.Vertex D) := SharedOption A

def nodePrice (default : (a : Fin D.resourceCount) → A a)
    (cost : (a : Fin D.resourceCount) → A a → ℚ) :
    (v : NodeReduction.Vertex D) → Options D A v → ℚ :=
  price (resourceVertex D) default cost

def liftedNodeLP (S : GlobalMenuSolution D.toInstance A) :
    UpperBound.NodeLP (NodeReduction.graph D) D.requestCount :=
  NodeReduction.toNodeLP D (liftSolution D S.toFractional)
    (liftSolution_feasible D S.toFractional S.toFractional_feasible)

theorem liftedNode_throughput (S : GlobalMenuSolution D.toInstance A)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (liftedNodeLP D S).compactNode i (resourceVertex D a) = ∑ option, S.usage i a option := by
  rw [UpperBound.NodeLP.compactNode_eq]
  let f := liftSolution D S.toFractional
  have feasible := liftSolution_feasible D S.toFractional S.toFractional_feasible
  calc
    _ = ∑ p : (graph D).Path (.leaf i false) (.leaf i true),
        if a ∈ (reduced D).pathResources ⟨i, p⟩ then f.flow i ((reduced D).encode i p) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [liftedNodeLP, NodeReduction.toNodeLP]
      by_cases member : resourceVertex D a ∈ p.val.support
      · have old := (reduced_resource_mem D i p a).mpr member
        simp only [ite_eq_left member, ite_eq_left old]
        rfl
      · have old : a ∉ (reduced D).pathResources ⟨i, p⟩ :=
          fun ha => member ((reduced_resource_mem D i p a).mp ha)
        simp only [ite_eq_right member, ite_eq_right old]
    _ = (reduced D).toInstance.resourceFlow f i a :=
      typed_resourceFlow (reduced D) f feasible i a
    _ = D.toInstance.resourceFlow S.toFractional i a :=
      transport_resourceFlow D.toInstance _ (reduced D).toInstance.allowed
        (reduced D).toInstance.uses (liftCode D) (liftCode_uses D) S.toFractional i a
    _ = ∑ option, S.usage i a option := S.toFractional_throughput i a

def fromGlobal (S : GlobalMenuSolution D.toInstance A) :
    CompactMenu.PathSolution (data D) (Options D A) where
  opening := extendValue (resourceVertex D) (fun _ => 1) S.opening
  usage i := extendValue (resourceVertex D) ((liftedNodeLP D S).compactNode i) (S.usage i)
  flow := (liftedNodeLP D S).flow
  opening_nonneg := extend_nonneg _ _ _ (fun _ => by norm_num) S.opening_nonneg
  opening_total v := by
    by_cases assigned : ∃ a, resourceVertex D a = v
    · obtain ⟨a, rfl⟩ := assigned
      rw [sum_extend_at _ (resourceVertex_injective D)]
      exact S.opening_total a
    · simpa only [sum_extend_free _ _ _ v assigned] using (le_rfl : (1 : ℚ) ≤ 1)
  usage_nonneg i := extend_nonneg _ _ _ ((liftedNodeLP D S).toCompact.node_nonneg i)
    (S.usage_nonneg i)
  capacity i := extend_mono _ _ _ _ _
    (fun v => ((liftedNodeLP D S).toCompact.capacity i v).trans
      ((liftedNodeLP D S).toCompact.opening_bounds v).2) (S.capacity i)
  flow_nonneg := (liftedNodeLP D S).flow_nonneg
  flow_unit := (liftedNodeLP D S).unit
  throughput i v := by
    by_cases assigned : ∃ a, resourceVertex D a = v
    · obtain ⟨a, rfl⟩ := assigned
      rw [sum_extend_at _ (resourceVertex_injective D), ← liftedNode_throughput]
      exact (liftedNodeLP D S).compactNode_eq i (resourceVertex D a)
    · rw [sum_extend_free _ _ _ v assigned]
      exact (liftedNodeLP D S).compactNode_eq i v

section Payment
variable {V I : Type} [Fintype V] [Fintype I] {B : V → Type} [∀ v, Fintype (B v)]

theorem affine_payment_separation (demand : I → ℚ)
    (buying rental opening : (v : V) → B v → ℚ) (usage : I → (v : V) → B v → ℚ) :
    (∑ v, ∑ a, (buying v a * opening v a + rental v a * ∑ i, demand i * usage i v a)) =
      (∑ v, ∑ a, buying v a * opening v a) +
        ∑ i, demand i * ∑ v, ∑ a, rental v a * usage i v a := by
  simp only [Finset.sum_add_distrib]
  congr 1
  calc
    (∑ v, ∑ a, rental v a * ∑ i, demand i * usage i v a) =
        ∑ v, ∑ a, ∑ i, demand i * (rental v a * usage i v a) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ v, ∑ i, ∑ a, demand i * (rental v a * usage i v a) :=
      Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
    _ = ∑ i, ∑ v, ∑ a, demand i * (rental v a * usage i v a) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

end Payment

theorem fromGlobal_cost (S : GlobalMenuSolution D.toInstance A)
    (default : (a : Fin D.resourceCount) → A a)
    (buying rental : (a : Fin D.resourceCount) → A a → ℚ) :
    (fromGlobal D S).cost (nodePrice D default buying) (nodePrice D default rental) =
      S.cost buying rental := by
  unfold CompactMenu.PathSolution.cost GlobalMenuSolution.cost
  rw [affine_payment_separation, affine_payment_separation]
  apply congrArg₂ (· + ·)
  · exact extension_cost (resourceVertex D) (resourceVertex_injective D) default buying S.opening _
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg (D.demand i * ·)
    exact extension_cost (resourceVertex D) (resourceVertex_injective D) default rental (S.usage i) _

def compactFromGlobal (S : GlobalMenuSolution D.toInstance A) :
    CompactMenu.Solution (data D) (Options D A) := (fromGlobal D S).toCompact

theorem compactFromGlobal_cost (S : GlobalMenuSolution D.toInstance A)
    (default : (a : Fin D.resourceCount) → A a)
    (buying rental : (a : Fin D.resourceCount) → A a → ℚ) :
    (compactFromGlobal D S).cost (nodePrice D default buying) (nodePrice D default rental) =
      S.cost buying rental := by
  exact fromGlobal_cost D S default buying rental

end BuyAtBulkTight.Tariff.GraphCompactMenu

#print axioms BuyAtBulkTight.Tariff.GraphCompactMenu.compactFromGlobal_cost
