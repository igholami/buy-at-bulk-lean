import BuyAtBulkTight.Execution.IntervalTransport

/-!
# Transport from input-path segments into one literal source array

A segment occupies the sum of the lengths of all earlier segments. Each interval
is shifted by that computed offset. Both validity and represented values follow
from the literal concatenation, so a descriptor never assumes random access to an
unexpanded path or a separate path oracle.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

def segmentOffset (segments : List (List Nat)) (i : Nat) : Nat :=
  (segments.take i).flatten.length

theorem segmentOffset_eq_sum (segments : List (List Nat)) (i : Nat) :
    segmentOffset segments i = ((segments.map List.length).take i).sum := by
  simp [segmentOffset, List.length_flatten]

theorem flatten_at_segment (segments : List (List Nat)) {i : Nat} (hi : i < segments.length) :
    segments.flatten = (segments.take i).flatten ++ segments[i] ++ (segments.drop (i + 1)).flatten := by
  conv_lhs => rw [← List.take_append_drop i segments]
  rw [List.flatten_append, List.drop_eq_getElem_cons hi, List.flatten_cons, List.append_assoc]

structure SegmentInterval (segments : List (List Nat)) where
  segment : Fin segments.length
  descriptor : Interval
  valid : descriptor.Valid segments[segment]

def SegmentInterval.global {segments : List (List Nat)} (d : SegmentInterval segments) : Interval :=
  d.descriptor.shift (segmentOffset segments d.segment.val)

theorem SegmentInterval.global_valid {segments : List (List Nat)} (d : SegmentInterval segments) :
    d.global.Valid segments.flatten := by
  rw [flatten_at_segment segments d.segment.isLt]
  exact d.descriptor.shift_valid d.valid _ _

theorem SegmentInterval.view_global {segments : List (List Nat)} (d : SegmentInterval segments) :
    view segments.flatten d.global = view segments[d.segment] d.descriptor := by
  rw [flatten_at_segment segments d.segment.isLt]
  exact view_shift d.valid _ _

theorem segment_intervals_valid {segments : List (List Nat)} (ds : List (SegmentInterval segments)) :
    ∀ d ∈ ds.map SegmentInterval.global, d.Valid segments.flatten := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  exact e.global_valid

theorem expand_segment_intervals {segments : List (List Nat)} (ds : List (SegmentInterval segments)) :
    expand segments.flatten (ds.map SegmentInterval.global) =
      (ds.map (fun d => view segments[d.segment] d.descriptor)).flatten := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, expand_cons, List.flatten_cons, d.view_global, ih]

end BuyAtBulkTight.Execution.CompactIntervals
