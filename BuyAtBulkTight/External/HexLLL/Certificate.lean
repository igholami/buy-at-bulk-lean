/-
Vendored from https://github.com/leanprover/hex-lll.git, commit 5676b60afa8401aea99c77091e94152d07e9c222.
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

public import BuyAtBulkTight.External.HexMatrix.Certificate

public section

-- Preserve this dependency's upstream default implicit parameter elaboration.
set_option autoImplicit true

/-!
Compatibility import for the packed matrix certificates, which now live in
`hex-matrix`. New consumers should import `HexMatrix.Certificate` directly.
-/
