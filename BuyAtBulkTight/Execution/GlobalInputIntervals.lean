import BuyAtBulkTight.Execution.SourceInputIntervals
import BuyAtBulkTight.Execution.InputSegments

/-!
# Original path identifiers in a single shared source array

The retained input paths are given consecutive identifiers. This file describes
that representation and proves that shifting a saved interval by its path offset
preserves every label. The offset-array construction itself is supplied by
`InputOffsetsMachine`; no expansion of a requested middle is used for a lookup.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Execution.CompactIntervals
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i)

def retainedSegments (encode : V → Nat) : List (List Nat) :=
  List.ofFn fun index : Fin (Fintype.card (InputPath lp ret)) =>
    let p := (Fintype.equivFin (InputPath lp ret)).symm index
    (lp.path p.1 p.2.val).val.support.map encode

@[simp] theorem retainedSegments_length (encode : V → Nat) :
    (retainedSegments lp ret encode).length = Fintype.card (InputPath lp ret) := by
  simp [retainedSegments]

theorem retainedSegments_at (encode : V → Nat) (p : InputPath lp ret) :
    (retainedSegments lp ret encode)[(Fintype.equivFin (InputPath lp ret) p).val]'(by simpa only [retainedSegments_length] using (Fintype.equivFin (InputPath lp ret) p).isLt) =
      (lp.path p.1 p.2.val).val.support.map encode := by
  simp only [retainedSegments, List.getElem_ofFn]
  exact congrArg (fun q : InputPath lp ret => (lp.path q.1 q.2.val).val.support.map encode)
    ((Fintype.equivFin (InputPath lp ret)).symm_apply_apply p)

theorem retainedSegments_size (encode : V → Nat) :
    (retainedSegments lp ret encode).flatten.length = retainedInputSize lp ret := by
  simp only [retainedSegments, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply, List.length_map]
  exact (Fintype.equivFin (InputPath lp ret)).symm.sum_comp
    (fun p : InputPath lp ret => (lp.path p.1 p.2.val).val.support.length)

theorem retainedSegments_size_le_original (encode : V → Nat) :
    (retainedSegments lp ret encode).flatten.length ≤ originalInputSize lp := by
  rw [retainedSegments_size]
  exact retainedInputSize_le_original lp ret

variable {lp ret}

def InputInterval.asSegment {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) :
    SegmentInterval (retainedSegments lp ret encode) where
  segment := ⟨(Fintype.equivFin (InputPath lp ret) ⟨i, d.path⟩).val, by
    simpa only [retainedSegments_length] using (Fintype.equivFin (InputPath lp ret) ⟨i, d.path⟩).isLt⟩
  descriptor := d.descriptor
  valid := by
    simp only [Fin.getElem_fin]
    rw [retainedSegments_at]
    exact d.valid encode

def InputInterval.global {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) : Interval :=
  (d.asSegment encode).global

theorem InputInterval.global_valid {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) :
    (d.global encode).Valid (retainedSegments lp ret encode).flatten :=
  (d.asSegment encode).global_valid

theorem InputInterval.view_global {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) :
    CompactIntervals.view (retainedSegments lp ret encode).flatten (d.global encode) = d.view encode := by
  rw [InputInterval.global, SegmentInterval.view_global]
  simp only [InputInterval.asSegment, Fin.getElem_fin, retainedSegments_at]
  rfl

theorem globalInputIntervals_valid {i : Fin h} (ds : List (InputInterval lp ret i)) (encode : V → Nat) :
    ∀ d ∈ ds.map (fun e => e.global encode), d.Valid (retainedSegments lp ret encode).flatten := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  exact e.global_valid encode

theorem expand_globalInputIntervals {i : Fin h} (ds : List (InputInterval lp ret i)) (encode : V → Nat) :
    expand (retainedSegments lp ret encode).flatten (ds.map (fun e => e.global encode)) =
      (ds.map (fun e => e.view encode)).flatten := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, expand_cons, List.flatten_cons, d.view_global, ih]

end BuyAtBulkTight.Execution.CenterPrefix
