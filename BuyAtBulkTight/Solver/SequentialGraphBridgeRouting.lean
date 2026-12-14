import BuyAtBulkTight.Solver.SequentialGraphBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! The full fractional routing maps and their exact original node/edge costs. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulk.EdgeOnlyGap
open scoped BigOperators
local instance graphRoutingDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) :=
  Classical.decEq _
local instance graphRoutingDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj :=
  Classical.decRel _
attribute [local instance] Classical.propDecidable

def projectRouting (D : GraphData) (f : (system D).FractionalRouting) :
    (NaturalLP.system D.toInstance).FractionalRouting where
  flow i := projectFlow D i (f.flow i)
  opening a := f.opening (resourceVertex D a)
  opening_nonneg a := f.opening_nonneg _
  opening_le_one a := f.opening_le_one _
  capacity i a := by rw [projectFlow_load]; exact f.capacity i _

def liftRouting (D : GraphData) (f : (NaturalLP.system D.toInstance).FractionalRouting) :
    (system D).FractionalRouting where
  flow i := liftFlow D i (f.flow i)
  opening := liftOpening D f.opening
  opening_nonneg v := by
    unfold liftOpening
    split_ifs
    · exact f.opening_nonneg _
    · norm_num
  opening_le_one v := by
    unfold liftOpening
    split_ifs
    · exact f.opening_le_one _
    · rfl
  capacity i v := by
    by_cases hv : ∃ a, resourceVertex D a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [liftOpening_resource, liftFlow_load]
      exact f.capacity i a
    · have hopen : liftOpening D f.opening v = 1 := by simp only [liftOpening, dif_neg hv]
      rw [hopen]
      rw [system_load]
      exact (liftFlow D i (f.flow i)).nodeLoad_le_one (NodeReduction.graph D) v

theorem nodeCost_sum (D : GraphData) (cost : Fin D.resourceCount → ℚ)
    (weight : NodeReduction.Vertex D → ℝ) :
    (∑ v, (nodeCost D cost v : ℝ) * weight v) =
      ∑ a, (cost a : ℝ) * weight (resourceVertex D a) := by
  simp only [nodeCost, Rat.cast_sum, apply_ite, Rat.cast_zero,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem nodeRental_sum (D : GraphData) (i : Fin D.requestCount)
    (weight : NodeReduction.Vertex D → ℝ) :
    (∑ v, ((D.demand i : ℝ) * (nodeCost D D.length v : ℝ)) * weight v) =
      ∑ a, ((D.demand i : ℝ) * (D.length a : ℝ)) * weight (resourceVertex D a) := by
  calc
    _ = (D.demand i : ℝ) * ∑ v, (nodeCost D D.length v : ℝ) * weight v := by
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    _ = (D.demand i : ℝ) * ∑ a, (D.length a : ℝ) * weight (resourceVertex D a) := by
      rw [nodeCost_sum]
    _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc]

theorem projectRouting_buying (D : GraphData) (f : (system D).FractionalRouting) :
    (projectRouting D f).buyingCost = f.buyingCost := by
  change (∑ a, (D.buying a : ℝ) * f.opening (resourceVertex D a)) =
    ∑ v, (nodeCost D D.buying v : ℝ) * f.opening v
  exact (nodeCost_sum D D.buying f.opening).symm

theorem projectRouting_rental (D : GraphData) (f : (system D).FractionalRouting) :
    (projectRouting D f).rentalCost = f.rentalCost := by
  unfold ResourceSystem.FractionalRouting.rentalCost
  apply Finset.sum_congr rfl
  intro i _
  change (∑ a, ((D.demand i : ℝ) * (D.length a : ℝ)) *
    (NaturalLP.system D.toInstance).load i (projectFlow D i (f.flow i)) a) =
      ∑ v, ((D.demand i : ℝ) * (nodeCost D D.length v : ℝ)) *
        (system D).load i (f.flow i) v
  calc
    _ = ∑ a, ((D.demand i : ℝ) * (D.length a : ℝ)) *
        (system D).load i (f.flow i) (resourceVertex D a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [projectFlow_load]
    _ = _ := (nodeRental_sum D i _).symm

theorem projectRouting_cost (D : GraphData) (f : (system D).FractionalRouting) :
    (projectRouting D f).cost = f.cost := by
  unfold ResourceSystem.FractionalRouting.cost
  rw [projectRouting_buying, projectRouting_rental]

theorem liftRouting_buying (D : GraphData) (f : (NaturalLP.system D.toInstance).FractionalRouting) :
    (liftRouting D f).buyingCost = f.buyingCost := by
  change (∑ v, (nodeCost D D.buying v : ℝ) * liftOpening D f.opening v) =
    ∑ a, (D.buying a : ℝ) * f.opening a
  rw [nodeCost_sum]
  simp only [liftOpening_resource]

theorem liftRouting_rental (D : GraphData) (f : (NaturalLP.system D.toInstance).FractionalRouting) :
    (liftRouting D f).rentalCost = f.rentalCost := by
  unfold ResourceSystem.FractionalRouting.rentalCost
  apply Finset.sum_congr rfl
  intro i _
  change (∑ v, ((D.demand i : ℝ) * (nodeCost D D.length v : ℝ)) *
    (system D).load i (liftFlow D i (f.flow i)) v) =
      ∑ a, ((D.demand i : ℝ) * (D.length a : ℝ)) *
        (NaturalLP.system D.toInstance).load i (f.flow i) a
  rw [nodeRental_sum]
  simp only [liftFlow_load]

theorem liftRouting_cost (D : GraphData) (f : (NaturalLP.system D.toInstance).FractionalRouting) :
    (liftRouting D f).cost = f.cost := by
  unfold ResourceSystem.FractionalRouting.cost
  rw [liftRouting_buying, liftRouting_rental]

end BuyAtBulkTight.Solver.Sequential.GraphBridge
