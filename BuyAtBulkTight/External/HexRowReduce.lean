/-
Vendored from https://github.com/leanprover/hex-row-reduce.git, commit e0457cf4a48eecc7c78922cef6f5f8616f0e9a42.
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

public import BuyAtBulkTight.External.HexRowReduce.RowEchelon
public import BuyAtBulkTight.External.HexRowReduce.Pivot
public import BuyAtBulkTight.External.HexRowReduce.Loop
public import BuyAtBulkTight.External.HexRowReduce.Span
public import BuyAtBulkTight.External.HexRowReduce.Nullspace
public import BuyAtBulkTight.External.HexRowReduce.Api

public section

/-!
The `HexRowReduce` library: executable row reduction for the dense
matrices of `HexMatrix`. It re-exports the elementary-operation algebra and
echelon contracts (`RowEchelon`), the pivot search and column elimination
(`Pivot`), the `rowReduce` loop and its correctness (`Loop`), and the row-span
and nullspace APIs (`Span`, `Nullspace`, `Api`).
-/
