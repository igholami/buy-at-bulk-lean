/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Compression.RequestGraphPrepare
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Compression.RequestProbeDialogue

/-! One fixed finite graph request machine for every dimension. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace RequestTable

noncomputable def graphRequestDispatch := Dialogue.dispatchWith prepare

noncomputable def graphRequestDispatchP :
    OracleSpec.WordDialogue.ProcedureOf inputCode Dialogue.carryCode graphRequestDispatch :=
  Dialogue.dispatchWithP prepareP

/-- A uniform finite adaptive machine, with the LLL reduction, row scan,
query construction, reply handling, and affine result encoding in the program. -/
noncomputable def graphRequestMachine : OracleSpec.BitProgram :=
  OracleSpec.WordDialogue.machine graphRequestDispatchP

end RequestTable
end Compression
end LinearProgramming
end Optimization
end OAI
