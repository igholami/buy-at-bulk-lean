/-
Vendored from https://github.com/leanprover/hex-matrix.git, commit 3ce0f3dcaf3b51a23af13aa15f8524f387aa015f.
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

public import BuyAtBulkTight.External.HexMatrix.Basic
public import BuyAtBulkTight.External.HexMatrix.Notation
public import BuyAtBulkTight.External.HexMatrix.Vector.Insert
public import BuyAtBulkTight.External.HexMatrix.DotProduct
public import BuyAtBulkTight.External.HexMatrix.Block
public import BuyAtBulkTight.External.HexMatrix.MatrixAlgebra
public import BuyAtBulkTight.External.HexMatrix.Winograd
public import BuyAtBulkTight.External.HexMatrix.Elementary
public import BuyAtBulkTight.External.HexMatrix.ElementaryAlgebra
public import BuyAtBulkTight.External.HexMatrix.Diagonal
public import BuyAtBulkTight.External.HexMatrix.Submatrix
public import BuyAtBulkTight.External.HexMatrix.Pad
public import BuyAtBulkTight.External.HexMatrix.Region
public import BuyAtBulkTight.External.HexMatrix.Strassen
public import BuyAtBulkTight.External.HexMatrix.Gram
public import BuyAtBulkTight.External.HexMatrix.Lattice
public import BuyAtBulkTight.External.HexMatrix.Certificate

public section

/-!
The `HexMatrix` library exposes the dense matrix core: the `Vector`-based
matrix representation, basic vector helpers, the dot product, dense matrix
algebra, elementary row/column operations, and submatrix/Gram helpers. The
row-echelon transforms, determinant APIs, and the executable Bareiss algorithm
live in the `HexRowReduce`, `HexDeterminant`, and `HexBareiss` libraries.
-/
