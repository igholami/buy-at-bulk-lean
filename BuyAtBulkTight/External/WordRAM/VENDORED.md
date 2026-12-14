# WordRAM dependency

Source: https://github.com/mahdi-jfri/WordRam

Pinned commit: `5e0efa9b01c6788c00b4e14df334179bd9aa7013`.

The selected import closure supplies the actual machine semantics, program logic,
linking, and standard array/graph routines used by the execution formalization.
Internal import module paths are rewritten. Namespace `WordRAM` is retained.
Upstream declares Lean 4.35.0-rc3; local compatibility is tested with the project
pin, Lean 4.34.0.

Lean 4.34 compatibility: the removed `List.mergeSort_append` proof of
`Std.mergeSort_halves` is replaced with the current `mergeSort`/`splitInTwo`
equations. An implementation-only `import all Init.Data.List.Sort.Basic`
provides access to those equations across module boundaries. No algorithm
or theorem statement is changed. The complete `Std.Sort` target compiles
under the project pin.

`Std.SortRec.mergeRec_meets` uses a local `maxHeartbeats` budget of 1,000,000
under Lean 4.34. Its unchanged proof exceeded the default 200,000-heartbeat
budget during the complete current-source gate. Only this theorem's elaboration
resource limit is adjusted; its statement, proof body, and program are unchanged.

No compiled dependency objects are imported as proof evidence.
