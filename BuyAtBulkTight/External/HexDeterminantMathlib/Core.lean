/-
Vendored from https://github.com/leanprover/hex-determinant-mathlib.git, commit 001818150bfeffc8699696e5ae8733723959292b.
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

public import BuyAtBulkTight.External.HexDeterminantMathlib.CoreTransport
public import BuyAtBulkTight.External.HexDeterminantMathlib.CorePlucker

public section

-- Preserve this dependency's upstream default implicit parameter elaboration.
set_option autoImplicit true

/-!
Mathlib-side determinant bridge for `hex-matrix-mathlib`, split by subject:
the permutation-sign bridge and ordered `nMatrix`/four-row transport helpers
(`CoreTransport`), and the four-row / double-row Plücker and Desnanot-Jacobi
assembly (`CorePlucker`). This module re-exports both.
-/
