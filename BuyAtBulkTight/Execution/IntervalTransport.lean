import BuyAtBulkTight.Execution.CompactIntervals

/-!
# Exact transport of descriptors through a shared forest layout

These are identities for the descriptors consumed by the verified compact reporter.
They preserve the represented labels, including their order, when a subtree array is
placed in a larger array or when a forest path is traversed in the opposite direction.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

def Interval.shift (offset : Nat) (d : Interval) : Interval :=
  ⟨offset + d.low, offset + d.high, d.backward⟩

def Interval.reverse (d : Interval) : Interval := ⟨d.low, d.high, !d.backward⟩

@[simp] theorem Interval.shift_length (offset : Nat) (d : Interval) :
    (d.shift offset).length = d.length := by
  simp only [Interval.shift, Interval.length]
  omega

@[simp] theorem Interval.reverse_length (d : Interval) :
    d.reverse.length = d.length := rfl

theorem Interval.shift_valid {base : List Nat} {d : Interval} (hd : d.Valid base)
    (before after : List Nat) :
    (d.shift before.length).Valid (before ++ base ++ after) := by
  simp only [Interval.Valid, Interval.shift, List.length_append]
  unfold Interval.Valid at hd
  omega

theorem Interval.reverse_valid {base : List Nat} {d : Interval} (hd : d.Valid base) :
    d.reverse.Valid base := hd

theorem Interval.shift_position {base : List Nat} {d : Interval} (hd : d.Valid base)
    (offset : Nat) {i : Nat} (hi : i < d.length) :
    (d.shift offset).position i = offset + d.position i := by
  unfold Interval.length at hi
  unfold Interval.Valid at hd
  cases hdir : d.backward <;> simp [Interval.shift, Interval.position, hdir] <;> omega

theorem view_shift {base : List Nat} {d : Interval} (hd : d.Valid base)
    (before after : List Nat) :
    view (before ++ base ++ after) (d.shift before.length) = view base d := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hid : i < d.length := by simpa using hi'
    have hb := d.position_bounds hd hid
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hi']
    rw [view_getD (by simpa using hid), view_getD hid, d.shift_position hd _ hid]
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    simp only [Nat.add_sub_cancel_left]
    exact List.getD_append _ _ _ _ hb.2.2

@[simp] theorem view_root (a : Nat) (base : List Nat) :
    view (a :: base) ⟨0, 1, false⟩ = [a] := by
  simp [view, Interval.length, Interval.position]

theorem view_prefix_cons (a : Nat) (base after : List Nat) {high : Nat}
    (hh : high ≤ base.length) :
    view (a :: (base ++ after)) ⟨0, high + 1, false⟩ =
      a :: view base ⟨0, high, false⟩ := by
  simp only [view, Interval.length, Nat.sub_zero, Interval.position,
    Bool.false_eq_true, ite_false, Nat.zero_add, List.range_succ_eq_map,
    List.map_cons, List.map_map]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact List.getD_append _ _ _ _ (by have := List.mem_range.mp hi; omega)

theorem view_reverse {base : List Nat} {d : Interval} (hd : d.Valid base) :
    view base d.reverse = (view base d).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hid : i < d.length := by simpa using hi
    have hj : d.length - 1 - i < d.length := by omega
    rw [← List.getD_eq_getElem _ 0 hi, view_getD (by simpa using hid)]
    rw [List.getElem_reverse]
    rw [← List.getD_eq_getElem _ 0 (by simpa using hj)]
    simp only [view_length]
    rw [view_getD hj]
    congr 1
    unfold Interval.Valid at hd
    unfold Interval.length at hid hj ⊢
    simp only [Interval.reverse, Interval.position]
    by_cases hdir : d.backward = true <;> simp [hdir] <;> omega

def reverseDescriptors (ds : List Interval) : List Interval := ds.reverse.map Interval.reverse

@[simp] theorem reverseDescriptors_length (ds : List Interval) :
    (reverseDescriptors ds).length = ds.length := by simp [reverseDescriptors]

theorem reverseDescriptors_valid {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) :
    ∀ d ∈ reverseDescriptors ds, d.Valid base := by
  intro d hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact Interval.reverse_valid (hd e (List.mem_reverse.mp he))

theorem expand_reverseDescriptors {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) :
    expand base (reverseDescriptors ds) = (expand base ds).reverse := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [reverseDescriptors, List.reverse_cons, List.map_append, List.map_singleton,
      expand_append, expand_cons, expand_nil, List.append_nil, List.reverse_append]
    rw [view_reverse (hd d (by simp))]
    have ht := ih (fun e he => hd e (by simp [he]))
    change expand base (reverseDescriptors ds) ++ _ = _
    rw [ht]

theorem expand_shift {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) (before after : List Nat) :
    expand (before ++ base ++ after) (ds.map (Interval.shift before.length)) = expand base ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, expand_cons]
    rw [view_shift (hd d (by simp)), ih (fun e he => hd e (by simp [he]))]

end BuyAtBulkTight.Execution.CompactIntervals
