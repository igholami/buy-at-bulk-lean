/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Lattice.BitRoundState
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Lattice.BitProbeCodes

/-! Physical framing of persistent rounding calls. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit
namespace Driver

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure OracleSpec

def envCode : Env → Word := prodCode (prodCode inputCode unaryCode) intMatrixCode
def carryCode : Carry → Word := prodCode envCode Probe.carryCode
def actionCode : Action → Word := sumCode id (prodCode id carryCode)

end Driver
end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI
