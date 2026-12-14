import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Optimization
import Lean.Util.CollectAxioms

/-!
Local release gate for the full imported linear-programming and arithmetic closure.
This file is application audit code, not part of the vendored upstream.
Both public and private theorem names are included, and `collectAxioms`
traverses their proof dependencies recursively.
-/
set_option autoImplicit false
set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let kernelEnv := env.checked.get
  let modules := env.header.moduleNames
  let inventories := env.header.moduleData
  unless modules.size == inventories.size do
    throwError "Module names and kernel inventories have different sizes"
  let mut seen : NameSet := {}
  let mut checked : Nat := 0
  let mut moduleCount : Nat := 0
  for idx in [:modules.size] do
    if (`BuyAtBulkTight.External.OAI).isPrefixOf modules[idx]! ||
        (modules[idx]!).toString.startsWith "BuyAtBulkTight.External.Hex" then
      let inventory := inventories[idx]!
      unless inventory.constNames.size == inventory.constants.size do
        throwError "Incomplete kernel declaration inventory: {modules[idx]!}"
      let mut moduleChecked : Nat := 0
      for name in inventory.constNames do
        if seen.contains name then continue
        seen := seen.insert name
        let some info := kernelEnv.find? name |
          throwError "Missing kernel declaration: {name}"
        match info with
        | .axiomInfo _ => throwError "Additional axiom declaration: {name}"
        | _ => pure ()
        if info.isTheorem then
          let axioms ← collectAxioms name
          for axiomName in axioms do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
              throwError "Unexpected axiom {axiomName} in {name}"
          checked := checked + 1
          moduleChecked := moduleChecked + 1
      moduleCount := moduleCount + 1
      logInfo m!"FULL_LP_MODULE {modules[idx]!}: {moduleChecked} theorems"
  unless checked > 0 do
    throwError "The full linear-programming audit checked no theorem declarations"
  logInfo m!"FULL LP/ARITHMETIC AXIOM AUDIT PASSED: {checked} public and private theorem declarations across {moduleCount} modules; only propext, Classical.choice, Quot.sound allowed."

#print axioms OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
#print OAI.Optimization.LinearProgramming.StronglyPolynomialOptimization
#print OAI.Optimization.LinearProgramming.RAM.Instr
