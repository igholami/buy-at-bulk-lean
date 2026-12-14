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

public import BuyAtBulkTight.External.HexGramSchmidt.Basic.Kernel
public import BuyAtBulkTight.External.HexGramSchmidt.Basic.Linearity
public import BuyAtBulkTight.External.HexGramSchmidt.Basic.Rat
public import BuyAtBulkTight.External.HexGramSchmidt.Basic.IntCast

public section

-- Preserve this dependency's upstream default implicit parameter elaboration.
set_option autoImplicit true

/-!
Integer Gram-Schmidt core for `hex-gram-schmidt`: the executable/noncomputable
basis and coefficient construction, its linearity and span/orthogonality
support, the rational-valued API, and the integer-cast layer. Split by subject
across `HexGramSchmidt/Basic/*`; this module re-exports them.
-/
