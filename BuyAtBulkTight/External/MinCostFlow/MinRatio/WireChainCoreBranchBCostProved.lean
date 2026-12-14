module

/-
Vendored dependency from mahdi-jfri/MinCostFlowAlmostLinear,
commit ed429e34c6c83449d922cad76e1cb47f26d7c4bf, Apache-2.0.
Original author: Mahdi JafariRaviz. See LICENSE and VENDORED.md.
Local modification: internal MinCostFlow and WordRAM import paths are prefixed
by BuyAtBulkTight.External; original declarations and proofs are retained.
-/

public import BuyAtBulkTight.External.MinCostFlow.MinRatio.WireChainCoreBranchBCostGoalKFBL
import BuyAtBulkTight.External.MinCostFlow.MinRatio.WireChainCoreBranchBCostProof

/-!
# The cost goal of Branch B (`WireChainCoreBranchBCostProved`)

`BranchBCostGoalKFBL` from `branchBCostFieldsKFBL_of_hyps`
(`WireChainCoreBranchBCostProof.lean`) and the field `ec0_eq` of the run.
-/

public section

namespace MinCostFlow.MinRatio

/-- **The cost goal of Branch B.** -/
theorem branchBCostGoalKFBL_proved : BranchBCostGoalKFBL :=
  fun H hTreeMul hMono hγk => branchBCostFieldsKFBL_of_hyps H hTreeMul hMono hγk H.ec0_eq

end MinCostFlow.MinRatio

end
