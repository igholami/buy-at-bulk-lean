# Pinned minimum-cost-flow dependency

Source: [mahdi-jfri/MinCostFlowAlmostLinear](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear), commit [`ed429e34c6c83449d922cad76e1cb47f26d7c4bf`](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear/tree/ed429e34c6c83449d922cad76e1cb47f26d7c4bf).

The upstream `formalization.yaml` credits **Mahdi JafariRaviz** as author and responsible maintainer and declares **Apache-2.0**. The complete upstream license is preserved in `LICENSE`. Original source documentation and attributions are retained. The upstream tree at this commit has no separate `NOTICE` file.

## Current algorithm dependency

The continuation imports the complete source dependency closure of
`MinCostFlow.Final.Theorem11Goals` at the same pinned revision. It comprises
**4,787 MinCostFlow modules** and uses **53 WordRAM modules**. The adjacent
WordRAM directory also includes ten standard-library modules for the local
execution proofs. `FULL_CLOSURE_MANIFEST.json` records the upstream source
hashes and every internal import edge, including `import all` and meta imports.
The two existing local application files remain separate from upstream sources.

The full closure is being compiled from source under the repository's pinned
Lean 4.34.0. Its completed theorem and recursive axiom audit must pass before
it can discharge the application's fast MCF guarantee. Source inclusion alone
is not that verification. The inherited `Audit.lean` below audits only its
mathematical imports; the expanded release audit will cover the full closure.

Compatibility changes are restricted to relocated import paths, elaboration
budgets on individual files, and explicit simplification of Boolean decisions
in `Spanner/Subgraph.lean` and Boolean equalities in `Bundle/SplitValid.lean`.
Further Lean 4.34 compatibility proofs make Boolean/Proposition filter
equalities explicit in `Spanner/Layouts.lean` and
`HierPaths/IndexArrays.lean`, name `Bool.not` explicitly in
`Expander/ExpanderPruningStepFlow.lean`, and identify the extensionally equal
decidable membership functions in `SparseCore/BundleRunsCore.lean`.
Those four target builds passed together. Their statements and algorithms
are unchanged.

`Spanner/ProgTask2StepsDrainLoop.t2Drain_node_loop_ptriple` likewise uses a
scoped 1,000,000-heartbeat budget after the default budget timed out under
Lean 4.34. Its proof body, statement, and all machine code are unchanged.

`Spanner/ProgTask2StepsMiddleInv.t2Middle_stepInv_mid` also uses a scoped
1,000,000-heartbeat budget after reaching the default 200,000 limit in
Lean 4.34. Only the elaboration budget changes; its invariant, hypotheses,
proof body, and machine program are unchanged.
No imported theorem statement is weakened.
Individual changes are visible in Git and in the local source against the
upstream hashes. The original 59 mathematical files remain unchanged except
for their prior path relocation/provenance comments.

## Historical mathematical selection

The original selection comprised **59 upstream Lean modules**, originally
**287,679 bytes**, needed by these targets:

* `MinCostFlow.IPM.IntegralOptimum`
* `MinCostFlow.Scaling.IntegralOptimality`
* `MinCostFlow.Scaling.StrongDuality`

That historical selection imported only Mathlib. The continuation adds the algorithm, machine semantics, runtime development, and the separately pinned WordRAM dependency as described above.

## Modifications and verification

The original declarations, theorem statements, proof terms, and `MinCostFlow` namespaces are unchanged. No hypotheses were weakened or removed. The only changes to the 59 copied files are internal import relocation from `MinCostFlow.` to `BuyAtBulkTight.External.MinCostFlow.`, and provenance/modification comments. `UPSTREAM_MANIFEST.json` records the original closure and hashes; `PORT_MANIFEST.json` records original and local hashes and these modification categories.

The upstream toolchain is Lean **4.35.0-rc3**. The selected sources are checked here with Lean **4.34.0** and Mathlib **v4.34.0**. No proof compatibility edits were needed for that historical selection. The current full-closure compatibility changes are listed above.

`Audit.lean` is a new local file, not upstream code. It imports the three selected targets and the local application helper below. It checks transitive axiom dependencies for all public and private theorem declarations whose names contain `MinCostFlow` or `BuyAtBulkTight.MCF`. It prints the principal theorem dependencies separately. Run:

```bash
lake build BuyAtBulkTight.External.MinCostFlow.Audit
```

Only `propext`, `Classical.choice`, and `Quot.sound` are accepted. Passing this gate concerns the selected actual imports, not unimported upstream modules.

## Exact interfaces

`MinCostFlow.Scaling.Circulation` is a finite directed multigraph with natural-number capacities and integer costs. Feasible real flows lie between zero and capacity and have zero net balance. Optimality compares against **all feasible real flows**.

* `Circulation.exists_integral_optimum` supplies an integral exact optimum without a solver premise. Its proof minimizes over bounded integer tables, excludes improving simple residual cycles, and uses the proved cycle decomposition to compare against real flows.
* `Circulation.exists_optimal_residual_potential` supplies integer potentials satisfying forward and reverse complementary reduced-cost inequalities at an integer optimum.
* `Circulation.exists_potential_of_closed_nonneg` supplies integer potentials when every active closed directed walk has nonnegative cost.
* `Circulation.strong_duality` supplies a feasible dual with equal objective at an integer optimum.
* `Circulation.exists_cycle_decomposition` writes a feasible nonnegative real circulation as at most `m` positively weighted nonempty closed walks, each using each edge at most once. This is a circulation theorem, not a ready source-to-target simple-path distribution theorem.

`MinCostFlow.Instance` allows integer lower/upper capacities and integer demands. Its `IsValid` predicate checks endpoint ranges and demand-list length. `MinCostFlow.IPM.exists_integral_minCostFlow I hI hne` supplies an integral exact optimum against all feasible real flows from validity and an actual feasible real flow. It assumes neither a minimum nor integral feasibility. Its proof uses compactness, fractional-cycle perturbation, and the independently proved rounding lemma.

These results establish mathematical existence and correctness. The application must construct its split-resource network, prove feasibility/scaling identities, and recover the required paths and prices. Those three mathematical targets do not themselves establish the application reduction or its running time. The full algorithm target requires its own completed build and axiom audit, and its composition with the application remains a separate proof.

## New local real-optimum potential bridge

`RealOptimalPotential.lean` is new project code, separate from the 59 unchanged upstream proof bodies. It proves `BuyAtBulkTight.MCF.exists_optimal_real_potential`: every real optimum of a valid general `MinCostFlow.Instance` admits integer vertex potentials. For each edge, potential at the tail minus potential at the head is at most its cost when its flow is below the upper capacity, and at least its cost when its flow is above the lower capacity. The result does not require an integral optimal flow. The natural-number-indexed interface evaluates directly at original edge endpoints; `_fin` supplies a finite-vertex variant.

The proof constructs two residual arcs per original edge, of capacity one exactly when the corresponding strict residual condition holds. A positive common minimum of the active real slacks gives a feasible augmentation step for any bounded residual circulation. Optimality of the original real flow therefore makes zero optimal in this concrete residual graph. The checked upstream integral residual-potential theorem then gives the required labels. This construction assumes no duality or residual-potential oracle beyond the imported proved theorem and no positive common-slack premise.

## Further Lean 4.34 compatibility checks

The full-closure continuation raises elaboration budgets (only) in
`IPM/Machine/BoundedSolver.lean` and `ConnectedBoundedSolver.lean`; both
individual targets compiled after that change. `SparseCore/BundleExamples.lean`
names `Bool.not` explicitly to disambiguate the parser, and that target also
compiled. These changes preserve the upstream algorithms and theorem
statements. The complete final algorithm target is still being compiled.

The expander decomposition compatibility pass makes the equivalence between
Boolean conjunction and decidable propositional conjunction explicit in
`DecomposeMath`, `DecomposePartBase`, `DecomposeLevelPart`, and
`DecomposeProgBounds`. The latter also uses the direct `Pairwise (≠)`
characterization of `Nodup`. These individual targets now compile.
`ExpanderDecomp/OneShotProg` and `RouteProgCsr` compile with higher local
elaboration budgets. All six changes preserve theorem statements and
algorithm syntax; no solver hypothesis is added. The final closure build
and recursive algorithm audit are still pending.

Three additional expander batch proofs (`RouteProgBatchHelpers`,
`RouteProgBatchStepSp`, and `RouteProgBatchBallStep`) use a scoped
`maxRecDepth 4000` to reduce the literal finite scratch-cell mask under Lean
4.34. Each individual target compiled successfully. These are elaboration
budget changes only; algorithms, theorem statements, and hypotheses are
unchanged. The complete final algorithm build is still in progress.

The next compatibility batch raises the local heartbeat budget for
`ExpanderDecomp/ProgStepBPost` and the recursion budget for the generated
proofs in `LinkCut/Prog/SplayStepPushPath`. Both targets compiled. In
`HierPaths/BuildProgSpacePoly`, an expensive nonlinear tactic call is replaced
by an explicit chain of natural-number inequalities proving the same space
bound; that target also compiled. These changes leave all theorem statements,
machine programs, and hypotheses unchanged. They do not by themselves close
the pending full-algorithm build or axiom audit.

The splay-loop credit theorem in `LinkCut/Prog/SplayAccess` compiles with a
scoped `maxHeartbeats 800000` under Lean 4.34. Its proof and statement are
unchanged. The subsequent link-cut forest interface modules also compile
in the ongoing full dependency build.

The Lean 4.34 build of `DynSpanner/Program/DynSpannerStepPosEmptyGlue`
uses a scoped `maxHeartbeats 800000` for `stepPosE_buildFinish`. The
unchanged proof passed its actual Lake target after the default budget
timed out. Its statement and all algorithm code are unchanged.

The Detect-loop continuation passes proof-only Lean 4.34 changes in
`MinRatio/DetectLoopProgram`: the appended edge argument is explicit, and
the reserved-region facts are accessed by projections so the returned
state's data fields reduce without an opaque conjunction recursor. No
program, theorem statement, or hypothesis is changed. The actual Lake
target passes. `MinRatio/InitDetectThresholds` passes with a scoped
`maxHeartbeats 800000` on its complete threshold/record population proof.
The successful targeted build output is retained in
`verification/mcf_detect_compatibility.log`; the full closure remains in
progress.

The spanner preparation proof in `Spanner/ProgWitnessPrep` uses the direct
`Pairwise (≠)` definition of `Nodup`, avoiding a version-specific
`Std.Irrefl` inference. The statement and program are unchanged. The scoped
heartbeat budgets for `LSF/Program/BridgeLemmas.deletedEdges_insert_branchFree`
and `LSF/Program/Lemma55Approx.lemma_5_5_approx` are 800000 under Lean 4.34.
All three actual Lake targets pass. Their successful build transcript is
`verification/mcf_spanner_lsf_compatibility.log`; this is a component check,
not yet the complete final algorithm audit.

The complete current-source gate found that
`LSF/Program/InitOneProgram.lsfInit_one_runs_for` exceeds its earlier scoped
800,000-heartbeat budget under Lean 4.34. Its local budget is now 2,000,000.
The proof body, theorem statement, assumptions, and machine program remain
unchanged; this adjusts only elaboration resources.

`Spanner/ProgTask2RoundMath.t2Round_math_spec` uses a local 1,000,000-heartbeat
budget after its unchanged proof exceeded the default 200,000 under Lean 4.34.
The round-shrinkage statement, hypotheses, proof body, and machine algorithms
are unchanged.

`Spanner/ProgTask2StepsMiddle.t2MiddleEdge_ptriple` uses a local
1,000,000-heartbeat budget after its unchanged proof exceeded the default
200,000 under Lean 4.34. Its statement, hypotheses, proof body, and machine
program are unchanged.

`Spanner/ProgSparsifyCost.sparsifyTotalCost_le_cap_with_time` uses a local
1,000,000-heartbeat budget after its unchanged proof exceeded the default
200,000 under Lean 4.34. The cost bound, hypotheses, proof body, and machine
program are unchanged.

`NarrowTop/Main.narrowMain_meets` uses a local 1,000,000-heartbeat budget
after its unchanged proof exceeded the default 200,000 under Lean 4.34.
Its procedure specification, hypotheses, proof body, and machine program
are unchanged.

`MinRatio/UpdateAssemblyPrep.solverUpdatePrepBody_runs` shares one proof
that the completed preparation state preserves every register below 16.
The eleven returned low-register equalities use that fact by transitivity,
instead of separately expanding the same nested states. This changes only
proof construction after a measured memory-resource failure in that final
projection block; theorem statements, hypotheses, and machine programs are
unchanged. The genuine target check is recorded separately by the current
source gate.

The same preparation proof restricts arithmetic side-goals in the inserted-copy
and table-growth/copy stages to their explicit natural-number inequalities.
The `clear * -` tactic removes unrelated representation and execution witnesses
from those local arithmetic goals before `omega`. Low-register disequalities
now follow directly from `r < 16`, and the final runtime inequality keeps only
the six previously proved component cost bounds. The four experimental cache
resets were removed after they failed to resolve the memory limit. These are
proof-construction changes only: public statements, assumptions, machine
programs, and runtime bounds are unchanged. The genuine Lake target passes with this proof construction under Lean 4.34;
its source hash, diagnostics, genuine artifacts, and memory telemetry are retained
in `verification/current_source_gate/updateassembly_arithmetic_context_fix.json`.

`SparseCore/Program/LSFWindowRepackAux.assemble_AuxAt` restricts 48 arithmetic
side-goals after its existing header proof to the required layout equations
and index/range inequalities. An isolated clone with progress markers and the original proofs located
the principal retained-memory growth in those post-header array proofs.
The explicit `Mathlib.Tactic.ClearExcept` import supports these local
`clear * -` steps before `omega`; unrelated memory and semantic witnesses
are excluded only from those arithmetic subgoals. All theorem statements,
assumptions, machine programs, runtime bounds, and resource settings remain
unchanged. Its first genuine canonical target check stopped at the memory
reserve after 68.534 seconds without a proof diagnostic; that interim version
was not accepted. The exact result and telemetry are in
`verification/current_source_gate/lsfrepack_arithmetic_context_fix.json`; the
isolated diagnostic is not accepted compilation evidence.

The follow-up isolated diagnostic exposed an indentation error in the new
`calc` subproof; that layout is corrected. It separately located retained
memory growth in `repackAuxProc_runs` during expression evaluation for the
final assignments and header stores. That proof now has 67 further local
context restrictions, retaining explicit numeric layout/word bounds, the
necessary memory-read facts for its first and last loads, and the two
numeric facts used by its final cost proof. No instruction, statement,
assumption, or option changes. The final source passes its normal native Lake target check with unchanged
source/environment fingerprints, exactly one compiled module, and complete
genuine artifacts. The accepted source and the full diagnostic/telemetry
receipt are bound in
`verification/current_source_gate/lsfrepack_execution_context_fix_native/result.json`.

`SparseCore/Program/LSFWindowRepackT.assemble_TBlockAt` restricts exactly
18 arithmetic side-goals after its existing header proof to explicit layout
equations and index/list bounds. An isolated original-proof marker diagnostic
located the principal retained-memory growth in those array/tracking proofs.
The explicit `Mathlib.Tactic.ClearExcept` import supports these local
`clear * -` steps before `omega`. Earlier header/index-loop proofs, the final
procedure proof, every statement, machine program, and option are unchanged.
The repaired source passes its genuine native Lake target with unchanged
source/environment fingerprints, exactly one compiled module, and complete
genuine artifacts. Marker diagnostics are excluded from accepted compilation
evidence. The source snapshots, patch, and site inventory are retained under
`verification/development/resource_diagnostics/lsf_window_repack_t/arithmetic_context_repair`;
the accepted result and telemetry are in
`verification/current_source_gate/lsfrepack_t_arithmetic_context_fix_native/result.json`.

`SparseCore/Program/OrdStoreMoveScan.ordMovePosSort_runs` uses a scoped
1,000,000-heartbeat budget after Lean 4.34 reported a deterministic `whnf`
timeout at the default 200,000. Its complete original source is byte-identical
after removing that one option: theorem statement, hypotheses, proof body,
machine program, and all other settings are unchanged. The repaired source
passes its genuine native Lake target with exactly one compiled module,
unchanged source/environment fingerprints, and complete genuine artifacts.
The original error and exact before/after snapshots are retained under
`verification/development/resource_diagnostics/ord_store_move_scan/heartbeat_repair`;
the accepted result and telemetry are in
`verification/current_source_gate/ordmovepossort_heartbeat_fix_native/result.json`.

`SparseCore/Program/OutStepJoin.osStep_runs` uses a scoped
1,000,000-heartbeat budget after Lean 4.34 reported deterministic tactic/`whnf`
timeouts at the default 200,000 in its final cost proof. Removing that single
option recovers every original source byte: theorem statement, hypotheses,
proof body, machine program, and other settings are unchanged. The repaired
source passes its genuine native Lake target with exactly one compiled module,
unchanged source/environment fingerprints, and complete genuine artifacts.
Exact source snapshots, patch, and original diagnostics are retained under
`verification/development/resource_diagnostics/out_step_join/heartbeat_repair`;
the accepted result and telemetry are in
`verification/current_source_gate/outstepjoin_heartbeat_fix_native/result.json`.

`SparseCore/Program/AssemblyEmpty.asmEmptyUpdateLoop_triple` uses a scoped
1,000,000-heartbeat budget after Lean 4.34 reported deterministic tactic/`whnf`
timeouts at the default 200,000. Removing the single option restores every
original source byte, including all statements, hypotheses, proof bodies,
programs, and other settings. The repaired source passes its genuine native
Lake target with exactly one compiled module, unchanged source/environment
fingerprints, and complete genuine artifacts. The downstream missing-private-
constant diagnostic is also absent from this successful check. Exact snapshots,
patch, and full original diagnostics are retained under
`verification/development/resource_diagnostics/assembly_empty/heartbeat_repair`;
the accepted result and telemetry are in
`verification/current_source_gate/assemblyempty_heartbeat_fix_native/result.json`.
