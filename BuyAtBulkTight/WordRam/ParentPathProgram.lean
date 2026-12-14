import BuyAtBulkTight.WordRam.ParentTraceProgram

/-! Forward-order path output: run the actual parent reader and reverse its
exact returned prefix in memory.  Only the prefix is reversed; padding is
preserved, and the total instruction bound is linear in the vertex count. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def traceForwardPath (tracer reverse : ℕ) (parents, source, target, vertices, output) {
  length := tracer(parents, source, target, vertices, output)
  ignored := reverse(output, length)
  return length
}

def traceForwardPathSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := (traceParentArraySpec w).pre
  post := fun (parents, _, source, target, path) args value => ⨆ (pp : ℕ) (output : ℕ),
    ⌜args = [pp, source, target, parents.length, output] ∧ value = path.length⌝ * Assn.list pp parents *
      Assn.list output (path.reverse ++ (parentTraceArray parents.length source path).drop path.length)

theorem traceForwardPath_meets {w : ℕ} {p : Program} {f tracer reverse : ℕ}
    (placed : p.procs[f]? = some (traceForwardPath tracer reverse))
    (tracePlaced : p.procs[tracer]? = some traceParentArray)
    (reversePlaced : p.procs[reverse]? = some Std.reverse) :
    Meets w p f ((traceForwardPathSpec w).withCost fun x _ => 200 * x.1.length + 300) := by
  have traceCorrect := traceParentArray_meets (w := w) tracePlaced
  have reverseCorrect := Std.reverse_meets (w := w) reversePlaced
  sep_enter ⟨parents, old, source, target, path⟩
  have bounded : path.length ≤ parents.length := by assumption
  have positive : 0 < path.length :=
    (show ParentChain (fun v => parents.getD v 0) source target path from by assumption).length_pos
  have splitOutput (base : ℕ) :
      Assn.list base (parentTraceArray parents.length source path) =
        Assn.list base path * Assn.list (base + path.length)
          ((parentTraceArray parents.length source path).drop path.length) := by
    conv_lhs => rw [parentTraceArray_eq_append parents.length source path bounded]
    rw [Assn.list_append]
  sep_step from (parents, old, source, target, path)
  sep_apply splitOutput output
  sep_step from path
  have joinOutput :
      Assn.list output path.reverse * Assn.list (output + path.length)
        ((parentTraceArray parents.length source path).drop path.length) =
      Assn.list output (path.reverse ++ (parentTraceArray parents.length source path).drop path.length) := by
    rw [Assn.list_append, List.length_reverse]
  sep_apply joinOutput
  sep_run

theorem traceForwardPath_meetsO {w : ℕ} {p : Program} {f tracer reverse : ℕ}
    (placed : p.procs[f]? = some (traceForwardPath tracer reverse))
    (tracePlaced : p.procs[tracer]? = some traceParentArray)
    (reversePlaced : p.procs[reverse]? = some Std.reverse) :
    MeetsO w p f (traceForwardPathSpec w) (fun x _ => x.1.length + 1) :=
  MeetsO.of_meets (traceForwardPath_meets placed tracePlaced reversePlaced) (by wram_dominated)

def parentPathProgram : Program := ⟨[traceForwardPath 1 2, traceParentArray, Std.reverse]⟩

theorem parentPathProgram_meets (w : ℕ) :
    Meets w parentPathProgram 0 ((traceForwardPathSpec w).withCost fun x _ => 200 * x.1.length + 300) :=
  traceForwardPath_meets (by rfl) (by rfl) (by rfl)

theorem parentPathProgram_deterministic : parentPathProgram.IsDeterministic := by
  simp [parentPathProgram, Program.IsDeterministic, traceForwardPath, traceParentArray,
    Std.reverse, Stmt.NoRand, forRange, forUp]

#print axioms parentPathProgram_meets

end BuyAtBulkTight.WordRam
