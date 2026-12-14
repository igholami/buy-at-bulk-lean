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

public import BuyAtBulkTight.External.HexRowReduce.RowEchelon.Elementary
public import BuyAtBulkTight.External.HexRowReduce.RowEchelon.Contracts

public section

-- Preserve this dependency's upstream default implicit parameter elaboration.
set_option autoImplicit true

/-!
Elementary row/column-operation algebra (`Elementary`) and the echelon-form data
and contracts (`Contracts`). This module re-exports them.
-/
