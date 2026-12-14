/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.NativePrice.Tape
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.BitRAM.PacketLayout

/-! Convert the actual BitRAM exchange-window invariant to a scalar-bit tape. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace NativePrice

open RAM OracleSpec

theorem scalarPacket_iff_wordAt {K : Type*} [AddMonoidWithOne K]
    (m : Memory K) (c : ℕ) (w : Word) : BitRAM.ScalarPacket m c w ↔ WordAt m c w := by
  have cv (b : Bool) : (BitRAM.bitScalar b : K)=(b.toNat:K) := by
    cases b <;> simp [BitRAM.bitScalar]
  simp only [BitRAM.ScalarPacket,WordAt,cv]

end NativePrice
end LinearProgramming
end Optimization
end OAI
