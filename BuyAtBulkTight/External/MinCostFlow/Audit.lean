import BuyAtBulkTight.External.MinCostFlow.IPM.IntegralOptimum
import BuyAtBulkTight.External.MinCostFlow.Scaling.IntegralOptimality
import BuyAtBulkTight.External.MinCostFlow.Scaling.StrongDuality
import BuyAtBulkTight.External.MinCostFlow.RealOptimalPotential
import Lean.Util.CollectAxioms

set_option autoImplicit false

/-! Local axiom audit of all public and private theorems in the selected
minimum-cost-flow dependency. This is a new local file, not upstream code. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, info) in env.constants do
    if info.isTheorem && ((name.toString.splitOn "MinCostFlow").length > 1 ||
        (name.toString.splitOn "BuyAtBulkTight.MCF").length > 1) then
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      checked := checked + 1
  logInfo m!"MCF MATHEMATICAL AXIOM AUDIT PASSED: {checked} theorem declarations; only propext, Classical.choice, Quot.sound allowed."

#print axioms MinCostFlow.Scaling.Circulation.exists_integral_optimum
#print axioms MinCostFlow.Scaling.Circulation.exists_optimal_residual_potential
#print axioms MinCostFlow.Scaling.Circulation.exists_potential_of_closed_nonneg
#print axioms MinCostFlow.Scaling.Circulation.strong_duality
#print axioms MinCostFlow.Scaling.Circulation.exists_cycle_decomposition
#print axioms MinCostFlow.IPM.exists_minCostFlow
#print axioms MinCostFlow.IPM.exists_integral_minCostFlow
#print axioms BuyAtBulkTight.MCF.exists_optimal_real_potential
