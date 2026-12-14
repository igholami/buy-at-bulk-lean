/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Compression.ServiceCanonicalWords
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.OracleSpec.Companion

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace GeneratorTable

open OracleSpec

variable {d e n : ℕ}

theorem publicWords_of_index (D : Matrix (Fin d) (Fin n) ℚ) (E : Matrix (Fin e) (Fin n) ℚ)
    (u : MinorLog.Index D E) : publicWords (MinorLog.indexEquiv D E u).val = MinorLog.words u.val := by
  rcases u with ⟨a,ha⟩
  cases a with
  | inl a =>
    change publicWords (.inl (MinorLog.squareEquiv d n a)) = MinorLog.squareWords 0 a
    simp [publicWords,tag,order,rowWord,colWord,MinorLog.squareEquiv,MinorLog.squareWords]
    rfl
  | inr a =>
    change publicWords (.inr (MinorLog.squareEquiv e n a)) = MinorLog.squareWords 1 a
    simp [publicWords,tag,order,rowWord,colWord,MinorLog.squareEquiv,MinorLog.squareWords]
    rfl

end GeneratorTable
end Compression
end LinearProgramming
end Optimization
end OAI
