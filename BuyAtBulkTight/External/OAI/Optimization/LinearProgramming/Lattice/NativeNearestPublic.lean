module

/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/


public import BuyAtBulkTight.External.HexLLL.Native
import all BuyAtBulkTight.External.HexLLLMathlib.ReductionInvariant

/-! The residue bound for the native tie convention comes from Kim Morrison's
[Hex LLL reduction invariants](https://github.com/leanprover/hex-lll-theory/blob/761108380d7bdae23181785d52703b4883388da1/HexLLLMathlib/ReductionInvariant.lean)
(© 2026 Lean FRO, LLC, Apache-2.0). -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice

open Hex.Internal

public theorem native_nearest_residue (a : ℤ) (d : ℕ) (hd : 0 < d) :
    2 * (a - LLLState.nearestQuotient a d * Int.ofNat d).natAbs ≤ d :=
  LLLState.nearestQuotient_residue_bound a d hd

end Lattice
end LinearProgramming
end Optimization
end OAI
