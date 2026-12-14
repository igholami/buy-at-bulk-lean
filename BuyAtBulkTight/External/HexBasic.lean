/-
Vendored from https://github.com/leanprover/hex-basic.git, commit 38d0794d2a3dae4ca080b40e0694d212cc357f33.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import BuyAtBulkTight.External.HexBasic.ArrayDecEq
public import BuyAtBulkTight.External.HexBasic.ExactDiv
public import BuyAtBulkTight.External.HexBasic.ExtTreeMap
public import BuyAtBulkTight.External.HexBasic.Fold
public import BuyAtBulkTight.External.HexBasic.List
public import BuyAtBulkTight.External.HexBasic.ModuleBoundaryTests
public import BuyAtBulkTight.External.HexBasic.OfFn
public import BuyAtBulkTight.External.HexBasic.Sort
public import BuyAtBulkTight.External.HexBasic.Rand
public import BuyAtBulkTight.External.HexBasic.Vector.Modify

public section

/-!
`HexBasic` is the lowest Mathlib-free `hex` library: a home for small,
general-purpose helpers that clearly belong in the standard library and are
reproduced here so the library remains Mathlib-free. It provides reusable
`ExtTreeMap` merge/traversal operations, the shared
`List.foldl` algebra (`HexBasic.Fold`), reusable list lemmas (`HexBasic.List`),
the `Batteries` list lemmas reproduced in `HexBasic.ListShim`, the
`Vector.modify` update helper, and
kernel-reducible `Array`/`Vector` equality (`HexBasic.ArrayDecEq`) and
`ofFn` (`HexBasic.OfFn`).

It also holds the shared exact-division contract (`HexBasic.ExactDiv`): the
total `exactDiv` wrapper with deterministic division by zero, the
`ExactDivLaws` package, and the coefficient-independent cancellation lemmas
that the fraction-free algorithms in `hex-resultant`, `hex-mv-gcd` and
`hex-poly-smith` share. (`hex-bareiss` solves the same problem one layer down,
against `HexArith.Int.exactDiv` on a fixed carrier, and does not depend on this
library.)
-/
