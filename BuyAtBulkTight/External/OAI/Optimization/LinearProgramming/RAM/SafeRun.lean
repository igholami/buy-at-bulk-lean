/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.CallableBase
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.EvalWeaken

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace RAM
namespace Callable
namespace Fragment

/-- Preserve the same physical instructions and clock while enlarging the allowed
set of scalars at every visited state. -/
theorem Run.weakenData {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P Q : K→Prop}
    {f : Fragment} {m t : Memory K} {k : ℕ} (h : f.Run P m k t) (all : ∀ y,P y→Q y) : f.Run Q m k t := by
  intro prog pc code
  obtain ⟨l,hl,real⟩:=h prog pc code
  exact ⟨l,hl,real.weaken (fun _ allows j => all _ (allows j))⟩

end Fragment
end Callable
end RAM
end LinearProgramming
end Optimization
end OAI
