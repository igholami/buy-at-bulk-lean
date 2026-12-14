/-
Vendored from https://github.com/leanprover/hex-gram-schmidt.git, commit b429e7229f1af397373da1da5ad1b06c8f9a8287.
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

public import BuyAtBulkTight.External.HexGramSchmidt.Int.Core
public import BuyAtBulkTight.External.HexGramSchmidt.Int.Scaled
public import BuyAtBulkTight.External.HexGramSchmidt.Int.Canonical
public import BuyAtBulkTight.External.HexGramSchmidt.Int.Invariant
public import BuyAtBulkTight.External.HexGramSchmidt.Int.Correspondence
public import BuyAtBulkTight.External.HexGramSchmidt.Int.Combination

public section

-- Preserve this dependency's upstream default implicit parameter elaboration.
set_option autoImplicit true

/-!
Executable Gram-determinant and scaled-coefficient surface for
`hex-gram-schmidt`, split by subject across `HexGramSchmidt/Int/*`: array/loop
machinery (`Core`), the scaled-coefficient and Gram-determinant surface
(`Scaled`), the canonical-coefficient predicate (`Canonical`), its Bareiss
row-invariant proofs (`Invariant`), the scaledCoeffRows correspondence
(`Correspondence`), and the integer row-combination support (`Combination`).
This module re-exports them.
-/
