/-
Vendored from https://github.com/leanprover/hex-determinant.git, commit dedc6f2f05b28ebeb66bb74c6d50f8975a67fa2e.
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

public import BuyAtBulkTight.External.HexDeterminant.Leibniz
public import BuyAtBulkTight.External.HexDeterminant.Enumeration
public import BuyAtBulkTight.External.HexDeterminant.Minor
public import BuyAtBulkTight.External.HexDeterminant.LastRow
public import BuyAtBulkTight.External.HexDeterminant.Permutation
public import BuyAtBulkTight.External.HexDeterminant.RowOps
public import BuyAtBulkTight.External.HexDeterminant.ColumnLinear
public import BuyAtBulkTight.External.HexDeterminant.Laplace
public import BuyAtBulkTight.External.HexDeterminant.CauchyBinet
public import BuyAtBulkTight.External.HexDeterminant.Triangular
public import BuyAtBulkTight.External.HexDeterminant.Gram
public import BuyAtBulkTight.External.HexDeterminant.Adjugate
public import BuyAtBulkTight.External.HexDeterminant.Plucker

public section

/-!
Determinant routines for `hex-determinant`: the generic Leibniz-formula
determinant for dense square matrices, the determinant behaviour of elementary
row/column operations, cofactor/adjugate theory, column-tuple (Cauchy-Binet)
expansion, and the two-row Plücker / Desnanot-Jacobi identities. The development
is split by subject across `HexDeterminant/*`; this module re-exports them.
-/
