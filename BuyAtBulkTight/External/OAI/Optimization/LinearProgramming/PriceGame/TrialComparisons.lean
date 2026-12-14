/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.Experts
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.StatesOracle

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace TrialExecution

open States

variable {N ne R : ℕ} {anchor : Fin N}

/-- The selected experts agree with the hidden costs at every comparison actually made
by the current trial. Comparisons outside the trial's log impose no restriction. -/
def LoggedComparisons (h : Hidden N R anchor) (experts : Fin ne → Expert N)
    (sel : Skeleton N → Fin ne) (ps : List (Probe N)) : Prop :=
  ∀ p ∈ ps, ∀ sk, sk.positive = h.positive → ∀ t ∈ sk.testsAt p,
    compare (featureValue (experts (sel sk)).raw t.feature) t.threshold =
      compare (featureValue (priority h) t.feature) t.threshold

theorem LoggedComparisons.mono {h : Hidden N R anchor} {experts : Fin ne → Expert N}
    {sel : Skeleton N → Fin ne} {smaller larger : List (Probe N)}
    (keeps : LoggedComparisons h experts sel larger) (sub : ∀ p ∈ smaller, p ∈ larger) :
    LoggedComparisons h experts sel smaller :=
  fun p hp => keeps p (sub p hp)

end TrialExecution
end PriceGame
end LinearProgramming
end Optimization
end OAI
