import BuyAtBulkTight.Tariff.GlobalMenuOptimum
import BuyAtBulk.EdgeOnlyGap.Items.RealLPCast

/-! Layer payments for every real feasible path distribution. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def realThroughput (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) : ℝ :=
  ∑ p, if a ∈ D.toInstance.uses p then f.2 i p else 0

theorem realThroughput_nonneg (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    0 ≤ realThroughput D f i a := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact hf.2.1 i p
  · exact le_rfl

theorem realThroughput_le_one (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    realThroughput D f i a ≤ 1 := (hf.2.2.2.2 i a).trans (hf.1 a).2

def realResourceLayers (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (a : Fin D.resourceCount) : ThroughputLayers D.requestCount :=
  sortedLayers (fun i => realThroughput D f i a) (demand D)
    (fun i => realThroughput_nonneg D f hf i a) (fun i => realThroughput_le_one D f hf i a) (demand_pos D)

def realTariffPayment (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (C : Fin D.resourceCount → ℝ → ℝ) : ℝ :=
  ∑ a, (realResourceLayers D f hf a).payment (C a)

def realTariffValue (D : GraphData) (C : Fin D.resourceCount → ℝ → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (f : RealFractionalSolution D.toInstance) (hf : RealFeasible D.toInstance f),
    realTariffPayment D f hf C = c}

theorem realThroughput_cast (D : GraphData) (f : D.toInstance.FractionalSolution)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    realThroughput D (castFractional D.toInstance f) i a = (D.toInstance.resourceFlow f i a : ℝ) := by
  simp only [realThroughput,castFractional,Instance.resourceFlow,Rat.cast_sum,apply_ite,Rat.cast_zero]

theorem realResourceLayers_cast (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (a : Fin D.resourceCount) :
    realResourceLayers D (castFractional D.toInstance f) ((realLPCast D.toInstance f).1.mpr hf) a =
      resourceLayers D f hf a := by
  unfold realResourceLayers resourceLayers
  simp only [realThroughput_cast]

theorem realTariffPayment_cast (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (C : Fin D.resourceCount → ℝ → ℝ) :
    realTariffPayment D (castFractional D.toInstance f) ((realLPCast D.toInstance f).1.mpr hf) C =
      fractionalTariffPayment D f hf C := by
  simp only [realTariffPayment,fractionalTariffPayment,realResourceLayers_cast D f hf]

end BuyAtBulkTight.Tariff.GraphLayers
