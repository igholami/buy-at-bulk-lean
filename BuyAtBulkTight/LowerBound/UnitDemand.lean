import BuyAtBulk.EdgeOnlyGap.Items.Theorem1

set_option autoImplicit false

/-!
The unit-demand lower bound retained from the authors' earlier formalization.
The imported proof has been rebuilt from source under the pinned toolchain.
`GapFamily` includes an unbounded sequence of request counts, matching
terminals, strictly positive rational edge data, polynomial instance size,
bounded coefficient encodings, and an attained real natural-LP optimum.
The gap is Omega(log h / log log h); no unit-demand Omega(log h) claim is made.
-/
namespace BuyAtBulkTight.LowerBound

/-- A complete graph-model unit-demand integrality-gap family. -/
theorem unit_demand_gap_family :
    ∃ F : ℕ → BuyAtBulk.GraphData, BuyAtBulk.EdgeOnlyGap.GapFamily F :=
  BuyAtBulk.EdgeOnlyGap.theorem1

#print axioms unit_demand_gap_family

end BuyAtBulkTight.LowerBound
