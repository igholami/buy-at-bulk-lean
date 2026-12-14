/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.NormalSubspace.Main
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ExtremalSign
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Compression.ServiceTheorem

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace NormalSubspace

theorem normal_decision : Nonempty Spec :=
  normal_decision_of_primitives PriceGame.extremalSignRecovery Compression.onlineMinorCompression

end NormalSubspace
end LinearProgramming
end Optimization
end OAI
