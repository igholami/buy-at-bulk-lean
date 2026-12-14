# Pinned proof dependency

Source: [https://github.com/leanprover/hex-lll.git](https://github.com/leanprover/hex-lll.git), commit `5676b60afa8401aea99c77091e94152d07e9c222`.

The selected dependency closure is part of the full proof of
`OAI.Optimization.LinearProgramming.strongly_polynomial_optimization`.
Its rational/address RAM has an ordinary fixed finite instruction set,
with no linear-programming oracle instruction. The program, instruction
bound, scalar bit bound, and correctness all require their source proofs.

The original Apache-2.0 license and source authorship notices are retained.
Only internal import paths have been relocated at this source-acquisition
checkpoint. The project keeps its pinned Lean 4.34.0 and Mathlib v4.34.0;
the OAI source revision uses Lean 4.34.1. Any necessary proof compatibility
changes will be recorded in incremental commits without weakening statements.

Compilation and the recursive private/public axiom audit are pending.
Source acquisition is not evidence of a successful algorithm verification.
The source manifest is `../OAI/LP_CLOSURE_MANIFEST.json`.

The 105-module Hex arithmetic closure has now compiled under Lean 4.34.0. Its 98 implementation modules explicitly restore the upstream default `autoImplicit true`; the surrounding application retains its strict implicit-parameter setting. Two original Gram-Schmidt proofs use larger scoped heartbeat budgets (`schurSigma_foldl_eq`: 1600000; `leadingGramMatrixInt_rowAdd_entry_inside`: 800000). No statement or executable algorithm changed. The exhaustive private/public kernel audit checks 6063 theorem declarations and permits only `propext`, `Classical.choice`, and `Quot.sound`; see `verification/hex_arithmetic_audit.lean` and `verification/hex_arithmetic_axioms.log`. The complete OAI LP build and audit are still pending.

## Recovery verification port, 14 December 2026

The project source check also prohibits unsafe declarations. The upstream
`withRecordCheckerOutcomeImpl` and `withRecordOutcomeImpl` implementations,
which add hidden benchmark tally effects to otherwise pure identity wrappers,
have therefore been removed together with their `implemented_by` attributes.
The wrappers keep their exact names, types, and kernel bodies `:= k`.
The certified checker/reducer values and proof statements are unchanged.
Explicit IO diagnostic APIs remain present; pure calls no longer update the
upstream benchmark tallies. The full current-source build and recursive audit
will validate this port; earlier audit logs describe their earlier source state.
