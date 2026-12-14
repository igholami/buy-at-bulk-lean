/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PrimalDual.ArrayRAM
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.InitialPairCopy

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace PrimalOutput
open RAM Geometry PrimalDual

private def diffBlock : Block:=OutputPass.scanFromRegs .difference 220 221 222 28
def assemble : Block:=.seq diffBlock InitialPair.copyBlock

def assembleTime (m d : ℕ) := (10*m+6)+uniformTableTime d m (InitialPair.readBound d m)

end PrimalOutput
end Recovery
end LinearProgramming
end Optimization
end OAI
