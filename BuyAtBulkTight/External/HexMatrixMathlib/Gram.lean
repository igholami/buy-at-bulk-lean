/-
Vendored from https://github.com/leanprover/hex-matrix-mathlib.git, commit 60118ab8450fe128d4eb496ed27a83421081814a.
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

public import BuyAtBulkTight.External.HexMatrixMathlib.Algebra
public import BuyAtBulkTight.External.HexMatrix.Gram

public section

-- Preserve this dependency's upstream default implicit parameter elaboration.
set_option autoImplicit true

/-!
The executable Gram matrix corresponds to `M * Mᵀ` under `matrixEquiv`.
-/

open Matrix

namespace HexMatrixMathlib

universe u

variable {R : Type u} {n m : Nat}

/-- The Gram matrix of the rows of `M` is `matrixEquiv M * (matrixEquiv M)ᵀ`. -/
@[simp, grind =] theorem matrixEquiv_gramMatrix [Semiring R] (M : Hex.Matrix R n m) :
    matrixEquiv (Hex.Matrix.gramMatrix M) = matrixEquiv M * (matrixEquiv M)ᵀ := by
  ext i j
  rw [matrixEquiv_apply, Hex.Matrix.getElem_gramMatrix, Matrix.mul_apply, dotProduct_eq]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.transpose_apply]
  grind

end HexMatrixMathlib
