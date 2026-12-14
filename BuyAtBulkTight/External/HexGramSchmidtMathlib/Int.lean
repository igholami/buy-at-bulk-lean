/-
Vendored from https://github.com/leanprover/hex-gram-schmidt-mathlib.git, commit c5c8f0561e94b06af7a05e2938ecdc07bc02d325.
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

public import BuyAtBulkTight.External.HexGramSchmidtMathlib.Int.GramDet
public import BuyAtBulkTight.External.HexGramSchmidtMathlib.Int.Augmented
public import BuyAtBulkTight.External.HexGramSchmidtMathlib.Int.Swap
public import BuyAtBulkTight.External.HexGramSchmidtMathlib.Int.RowAdd

public section

-- Preserve this dependency's upstream default implicit parameter elaboration.
set_option autoImplicit true

/-!
Mathlib correspondence for the integer Gram-determinant / scaled-coefficient
surface, split by subject across `HexGramSchmidtMathlib/Int/*`: the
`gramDet_eq_prod_normSq` helpers (`GramDet`), the augmented-Gram determinantal
identification (`Augmented`), the adjacent-swap pivot product (`Swap`), and the
row-add / scaledCoeffs-update / independence / singular-prefix lemmas
(`RowAdd`). This module re-exports them.
-/
