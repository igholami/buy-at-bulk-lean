/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.UniformFootprint
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Compression.UniformDet
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Compression.UniformBirdCell

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open RAM

private def determinantScratch (p : ℕ) := [2,3,4,5,6,7,8,9,10,13].contains p

/-- The address-bank frame applies to the original safe run itself. -/
theorem uniformDet_address_frame {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : Memory K → Prop} {m t : Memory K} {k : ℕ}
    (run : Block.Eval P (uniformDetBlock uniformBirdCell) m k t) (p : ℕ)
    (hp : p ∉ ({2,3,4,5,6,7,8,9,10,13} : Finset ℕ)) : t.index p = m.index p := by
  apply run.address_frame_of_list determinantScratch (by rfl) (by rfl)
  simpa [determinantScratch] using hp

end Compression
end LinearProgramming
end Optimization
end OAI
