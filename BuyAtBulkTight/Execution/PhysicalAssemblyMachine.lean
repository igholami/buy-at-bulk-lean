import BuyAtBulkTight.Execution.PrivateForestMachine
import BuyAtBulkTight.Execution.MiddleForestMachine

/-!
# One executed caller for the private and selected-middle physical arrays

The second construction starts at the physical index returned by the first.
Both share the original retained-path source array and write consecutive label
and parent ranges. The eight-procedure closed program accounts for every call,
pointer calculation, copy, and saved root/start/final-edge store.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

structure AssemblyInput (C E : Type) where
  source : List Nat
  centers : List (CenterPlan C)
  middles : List (MiddlePlan E)
  oldPrivateLabels : List Nat
  oldPrivateParents : List Nat
  oldStarts : List Nat
  oldRoots : List Nat
  oldMiddleLabels : List Nat
  oldMiddleParents : List Nat
  oldLeftEnds : List Nat
  oldRightEnds : List Nat

def AssemblyInput.privateInput {C E : Type} (input : AssemblyInput C E) : ForestInput C :=
  ⟨input.source, input.centers, input.oldPrivateLabels, input.oldPrivateParents, input.oldStarts, input.oldRoots⟩

def AssemblyInput.middleInput {C E : Type} (input : AssemblyInput C E) : MiddleForestInput E :=
  ⟨input.source, input.middles, input.oldMiddleLabels, input.oldMiddleParents, input.oldLeftEnds, input.oldRightEnds⟩

wram_def constructPhysical (privateBuilder middleBuilder : Nat)
    (source, sourceLength, centerLabels, centerCounts, centers, centerLows, centerHighs, centerDirections,
      counts, lefts, rights, links, lows, highs, directions,
      labelsOut, parentsOut, startsOut, rootsOut, leftEndsOut, rightEndsOut, first) {
  middleFirst := privateBuilder(source, sourceLength, centerLabels, centerCounts, centers,
    centerLows, centerHighs, centerDirections, labelsOut, parentsOut, startsOut, rootsOut, first)
  finish := middleBuilder(source, sourceLength, counts, lefts, rights, links, lows, highs, directions,
    labelsOut + (middleFirst - first), parentsOut + (middleFirst - first), leftEndsOut, rightEndsOut, middleFirst)
  return finish
}

def assemblySpec (C E : Type) (w : Nat) : Spec (AssemblyInput C E) where
  pre := fun input args =>
    ⨆ (source : Nat) (centers : Nat) (centerCounts : Nat) (clo : Nat) (chi : Nat) (cdir : Nat)
      (counts : Nat) (lefts : Nat) (rights : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (startsOut : Nat) (rootsOut : Nat)
      (leftEndsOut : Nat) (rightEndsOut : Nat) (first : Nat),
    ⌜args = [source, input.source.length, centers, centerCounts, input.centers.length, clo, chi, cdir,
        counts, lefts, rights, input.middles.length, lo, hi, dir,
        labelsOut, parentsOut, startsOut, rootsOut, leftEndsOut, rightEndsOut, first] ∧
      input.oldPrivateLabels.length = privateVertexCount input.centers ∧
      input.oldPrivateParents.length = privateVertexCount input.centers ∧
      input.oldStarts.length = (forestSlots input.centers).length ∧ input.oldRoots.length = input.centers.length ∧
      input.oldMiddleLabels.length = middleVertexCount input.middles ∧
      input.oldMiddleParents.length = middleVertexCount input.middles ∧
      input.oldLeftEnds.length = input.middles.length ∧ input.oldRightEnds.length = input.middles.length ∧
      (∀ d ∈ forestSlots input.centers, d.Valid input.source) ∧
      (∀ d ∈ middleSlots input.middles, d.Valid input.source) ∧
      (∀ p ∈ input.middles, p.Before (first + privateVertexCount input.centers)) ∧
      centers + input.centers.length < 2 ^ w ∧ centerCounts + input.centers.length < 2 ^ w ∧
      clo + (forestSlots input.centers).length < 2 ^ w ∧ chi + (forestSlots input.centers).length < 2 ^ w ∧
      cdir + (forestSlots input.centers).length < 2 ^ w ∧
      startsOut + (forestSlots input.centers).length < 2 ^ w ∧ rootsOut + input.centers.length < 2 ^ w ∧
      counts + input.middles.length < 2 ^ w ∧ lefts + input.middles.length < 2 ^ w ∧ rights + input.middles.length < 2 ^ w ∧
      lo + (middleSlots input.middles).length < 2 ^ w ∧ hi + (middleSlots input.middles).length < 2 ^ w ∧
      dir + (middleSlots input.middles).length < 2 ^ w ∧
      leftEndsOut + input.middles.length < 2 ^ w ∧ rightEndsOut + input.middles.length < 2 ^ w ∧
      labelsOut + privateVertexCount input.centers + middleVertexCount input.middles < 2 ^ w ∧
      parentsOut + privateVertexCount input.centers + middleVertexCount input.middles < 2 ^ w ∧
      first + privateVertexCount input.centers + middleVertexCount input.middles < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source input.source * Assn.list centers (input.centers.map CenterPlan.label) *
      Assn.list centerCounts (input.centers.map (fun p => p.branches.length)) *
      Assn.list clo (lows (forestSlots input.centers)) * Assn.list chi (highs (forestSlots input.centers)) *
      Assn.list cdir (directions (forestSlots input.centers)) *
      Assn.list counts (input.middles.map (fun p => p.intervals.length)) *
      Assn.list lefts (input.middles.map MiddlePlan.left) * Assn.list rights (input.middles.map MiddlePlan.right) *
      Assn.list lo (lows (middleSlots input.middles)) * Assn.list hi (highs (middleSlots input.middles)) *
      Assn.list dir (directions (middleSlots input.middles)) *
      Assn.list labelsOut (input.oldPrivateLabels ++ input.oldMiddleLabels) *
      Assn.list parentsOut (input.oldPrivateParents ++ input.oldMiddleParents) *
      Assn.list startsOut input.oldStarts * Assn.list rootsOut input.oldRoots *
      Assn.list leftEndsOut input.oldLeftEnds * Assn.list rightEndsOut input.oldRightEnds
  post := fun input args value =>
    ⨆ (source : Nat) (centers : Nat) (centerCounts : Nat) (clo : Nat) (chi : Nat) (cdir : Nat)
      (counts : Nat) (lefts : Nat) (rights : Nat) (lo : Nat) (hi : Nat) (dir : Nat)
      (labelsOut : Nat) (parentsOut : Nat) (startsOut : Nat) (rootsOut : Nat)
      (leftEndsOut : Nat) (rightEndsOut : Nat) (first : Nat),
    ⌜args = [source, input.source.length, centers, centerCounts, input.centers.length, clo, chi, cdir,
        counts, lefts, rights, input.middles.length, lo, hi, dir,
        labelsOut, parentsOut, startsOut, rootsOut, leftEndsOut, rightEndsOut, first] ∧
      value = first + privateVertexCount input.centers + middleVertexCount input.middles⌝ *
      Assn.list source input.source * Assn.list centers (input.centers.map CenterPlan.label) *
      Assn.list centerCounts (input.centers.map (fun p => p.branches.length)) *
      Assn.list clo (lows (forestSlots input.centers)) * Assn.list chi (highs (forestSlots input.centers)) *
      Assn.list cdir (directions (forestSlots input.centers)) *
      Assn.list counts (input.middles.map (fun p => p.intervals.length)) *
      Assn.list lefts (input.middles.map MiddlePlan.left) * Assn.list rights (input.middles.map MiddlePlan.right) *
      Assn.list lo (lows (middleSlots input.middles)) * Assn.list hi (highs (middleSlots input.middles)) *
      Assn.list dir (directions (middleSlots input.middles)) *
      Assn.list labelsOut (forestLabels input.source input.centers ++ middleLabels input.source input.middles) *
      Assn.list parentsOut (forestParents first input.centers ++
        middleParents (first + privateVertexCount input.centers) input.middles) *
      Assn.list startsOut (forestStarts first input.centers) * Assn.list rootsOut (forestRoots first input.centers) *
      Assn.list leftEndsOut ((middleEnds (first + privateVertexCount input.centers) input.middles).map (fun e => e.2.1)) *
      Assn.list rightEndsOut ((middleEnds (first + privateVertexCount input.centers) input.middles).map (fun e => e.2.2))

def assemblyCost {C E : Type} (input : AssemblyInput C E) : Nat :=
  forestCost input.privateInput + middleForestCost input.middles + 200

set_option maxHeartbeats 1500000 in
theorem constructPhysical_meets {C E : Type} {w : Nat} {program : Program}
    {proc privateBuilder privateRoot branches copier reader middleBuilder span : Nat}
    (hp : program.procs[proc]? = some (constructPhysical privateBuilder middleBuilder))
    (hprivate : program.procs[privateBuilder]? = some (writeForest privateBuilder privateRoot))
    (hroot : program.procs[privateRoot]? = some (writePrivate branches))
    (hbranches : program.procs[branches]? = some (writeBranches branches copier))
    (hcopier : program.procs[copier]? = some (copyMiddle reader))
    (hreader : program.procs[reader]? = some compactRead)
    (hmiddle : program.procs[middleBuilder]? = some (writeMiddles middleBuilder span copier))
    (hspan : program.procs[span]? = some (intervalSpan span)) :
    Meets w program proc ((assemblySpec C E w).withCost fun input _ => assemblyCost input) := by
  have hprivateRun := writeForest_meets (C := C) (w := w) hprivate hroot hbranches hcopier hreader
  have hmiddleRun := writeMiddles_meets (E := E) (w := w) hmiddle hspan hcopier hreader
  sep_enter input with hpl hpp hstarts hroots hml hmp hle hre hvalidPrivate hvalidMiddle hbefore
    hc hcc hclo hchi hcdir hstartsRoom hrootsRoom hm hlefts hrights hlo hhi hdir
    hleRoom hreRoom hlabelRoom hparentRoom hfirstRoom hcap
  simp only [assemblySpec, Spec.withCost, Assn.list_append, forestLabels_length, forestParents_length,
    hpl, hpp]
  sep_step from input.privateInput
  simp only [AssemblyInput.privateInput] at *
  sep_step from input.middleInput
  simp only [AssemblyInput.middleInput] at *
  sep_run
  all_goals try simp only [assemblyCost, AssemblyInput.privateInput, AssemblyInput.middleInput,
    Nat.cast_add, Nat.cast_ofNat] at *
  all_goals omega

def physicalAssemblyProgram : Program :=
  ⟨[constructPhysical 1 6, writeForest 1 2, writePrivate 3, writeBranches 3 4,
    copyMiddle 5, compactRead, writeMiddles 6 7 4, intervalSpan 7]⟩

theorem physicalAssemblyProgram_correct (C E : Type) (w : Nat) :
    Meets w physicalAssemblyProgram 0 ((assemblySpec C E w).withCost fun input _ => assemblyCost input) :=
  constructPhysical_meets (privateBuilder := 1) (privateRoot := 2) (branches := 3)
    (copier := 4) (reader := 5) (middleBuilder := 6) (span := 7)
    (by simp [physicalAssemblyProgram]) (by simp [physicalAssemblyProgram])
    (by simp [physicalAssemblyProgram]) (by simp [physicalAssemblyProgram])
    (by simp [physicalAssemblyProgram]) (by simp [physicalAssemblyProgram])
    (by simp [physicalAssemblyProgram]) (by simp [physicalAssemblyProgram])

theorem physicalAssemblyProgram_deterministic : physicalAssemblyProgram.IsDeterministic := by
  simp [physicalAssemblyProgram, Program.IsDeterministic, constructPhysical, writeForest, writePrivate,
    writeBranches, copyMiddle, compactRead, writeMiddles, intervalSpan, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.PhysicalForest
