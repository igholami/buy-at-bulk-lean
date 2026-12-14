module

/-
Vendored dependency from mahdi-jfri/MinCostFlowAlmostLinear,
commit ed429e34c6c83449d922cad76e1cb47f26d7c4bf, Apache-2.0.
Original author: Mahdi JafariRaviz. See LICENSE and VENDORED.md.
Local modification: internal MinCostFlow and WordRAM import paths are prefixed
by BuyAtBulkTight.External; original declarations and proofs are retained.
-/

public import BuyAtBulkTight.External.MinCostFlow.MinRatio.WireChainCoreBranchBModelGoalKFBL
import BuyAtBulkTight.External.MinCostFlow.MinRatio.WireChainCoreBranchBModelProofBase
import BuyAtBulkTight.External.MinCostFlow.MinRatio.WireChainCoreBranchBModelProofKeep
import BuyAtBulkTight.External.MinCostFlow.MinRatio.WireChainCoreBranchBModelProofLink

/-!
# Proof of `BranchBModelGoalKFBL` (`WireChainCoreBranchBModelProof`)

Assembles `branchBModelGoalKFBL_proved : BranchBModelGoalKFBL` from the field proofs in
`WireChainCoreBranchBModelProofBase`, `WireChainCoreBranchBModelProofKeep`, and
`WireChainCoreBranchBModelProofLink`.
-/

public section

namespace MinCostFlow.MinRatio

/-- **Proof of `BranchBModelGoalKFBL`**: for every run `H : BranchBRunKFBL` of Branch B of the
chain core, all 13 model and kept-word fields of `BranchBModelFieldsKFBL` hold at the final state
`H.out`. -/
theorem branchBModelGoalKFBL_proved : BranchBModelGoalKFBL :=
  fun H =>
    { names := branchBModel_names H
      frPos := branchBModel_frPos H
      link := branchBModel_link H
      newForest := branchBModel_newForest H
      newSub := branchBModel_newSub H
      sched := branchBModel_sched H
      slotModel := branchBModel_slotModel H
      rootDir := branchBModel_rootDir H
      header := branchBModel_header H
      table := branchBModel_table H
      metaCells := branchBModel_metaCells H
      fresh := branchBModel_fresh H
      frameMem := branchBModel_frameMem H }

end MinCostFlow.MinRatio
