import BuyAtBulkTight.Execution.OccurrenceKeys

/-!
# Semantics of oriented intervals in a shared base array

Each descriptor names a half-open interval and its direction. The represented walk is
only a specification: the machine scanner reads the descriptors and queries the sparse
index, without constructing this concatenation. Empty intervals are allowed.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

open BuyAtBulkTight.Execution.OccurrenceKeys

structure Interval where
  low : Nat
  high : Nat
  backward : Bool
  deriving DecidableEq, Inhabited

def Interval.length (d : Interval) : Nat := d.high - d.low

def Interval.Valid (d : Interval) (base : List Nat) : Prop :=
  d.low ≤ d.high ∧ d.high ≤ base.length

def Interval.position (d : Interval) (i : Nat) : Nat :=
  if d.backward then d.high - 1 - i else d.low + i

def view (base : List Nat) (d : Interval) : List Nat :=
  (List.range d.length).map fun i => base.getD (d.position i) 0

@[simp] theorem view_length (base : List Nat) (d : Interval) :
    (view base d).length = d.length := by simp [view]

theorem view_getD {base : List Nat} {d : Interval} {i : Nat} (hi : i < d.length) :
    (view base d).getD i 0 = base.getD (d.position i) 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [view, List.getElem_map, List.getElem_range]

theorem Interval.position_bounds {base : List Nat} {d : Interval}
    (hd : d.Valid base) {i : Nat} (hi : i < d.length) :
    d.low ≤ d.position i ∧ d.position i < d.high ∧ d.position i < base.length := by
  unfold Interval.Valid at hd
  unfold Interval.length at hi
  unfold Interval.position
  split <;> omega

/-- A one-based last position in a complete sequence. -/
def LastLabel (xs : List Nat) (label answer : Nat) : Prop :=
  LastPosition xs label 0 xs.length answer

theorem LastLabel.bound {xs : List Nat} {label answer : Nat}
    (h : LastLabel xs label answer) : answer ≤ xs.length := by
  rcases h with ⟨rfl, _⟩ | ⟨hpos, hlt, _⟩ <;> omega

theorem lastLabel_zero_iff {xs : List Nat} {label : Nat} :
    LastLabel xs label 0 ↔ label ∉ xs := by
  constructor
  · intro h hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    rcases h with ⟨_, hn⟩ | ⟨hf, _⟩
    · apply hn i hi (by omega) hi
      simpa only [List.getD_eq_getElem _ _ hi] using he
    · omega
  · intro hn
    left
    refine ⟨rfl, ?_⟩
    intro i hi _ _ he
    apply hn
    rw [List.getD_eq_getElem _ _ hi] at he
    exact he ▸ List.getElem_mem hi

theorem LastLabel.unique {xs : List Nat} {label a b : Nat}
    (ha : LastLabel xs label a) (hb : LastLabel xs label b) : a = b := by
  rcases ha with ⟨rfl, hn⟩ | ⟨ha, hal, hah, _, _, ham⟩
  · rcases hb with ⟨rfl, _⟩ | ⟨hb, hbl, hbh, _, _, _⟩
    · rfl
    · exact False.elim (hn (b - 1) hbl (by omega) hbl hbh)
  · rcases hb with ⟨rfl, hn⟩ | ⟨hb, hbl, hbh, _, _, hbm⟩
    · exact False.elim (hn (a - 1) hal (by omega) hal hah)
    · have hab := ham (b - 1) hbl hbh (by omega) hbl
      have hba := hbm (a - 1) hal hah (by omega) hal
      omega

/-- A nonzero reply in the right operand is also the last occurrence in the concatenation. -/
theorem LastLabel.append_right {xs ys : List Nat} {label answer : Nat}
    (hy : LastLabel ys label answer) (hp : 0 < answer) :
    LastLabel (xs ++ ys) label (xs.length + answer) := by
  rcases hy with ⟨hz, _⟩ | ⟨_, ha, hh, _, _, hm⟩
  · omega
  · right
    have he : xs.length + answer - 1 - xs.length = answer - 1 := by omega
    refine ⟨by omega, by simp; omega, ?_, by omega, by simp; omega, ?_⟩
    · rw [List.getD_append_right _ _ _ _ (by omega), he]
      exact hh
    · intro i hi hv _ _
      by_cases hil : i < xs.length
      · omega
      · have hir : i - xs.length < ys.length := by simp only [List.length_append] at hi; omega
        rw [List.getD_append_right _ _ _ _ (by omega)] at hv
        have hh := hm (i - xs.length) hir hv (by omega) hir
        omega

/-- A suffix containing no copy of the label preserves the left operand's last reply. -/
theorem LastLabel.append_none {xs ys : List Nat} {label answer : Nat}
    (hx : LastLabel xs label answer) (hy : label ∉ ys) :
    LastLabel (xs ++ ys) label answer := by
  by_cases hz : answer = 0
  · subst answer
    exact lastLabel_zero_iff.mpr (by simpa using And.intro (lastLabel_zero_iff.mp hx) hy)
  · rcases hx with ⟨hf, _⟩ | ⟨hp, ha, hh, _, _, hm⟩
    · exact False.elim (hz hf)
    · right
      refine ⟨hp, by simp; omega, ?_, by omega, by simp; omega, ?_⟩
      · rw [List.getD_append _ _ _ _ ha]
        exact hh
      · intro i hi hv _ _
        by_cases hil : i < xs.length
        · rw [List.getD_append _ _ _ _ hil] at hv
          exact hm i hil hv (by omega) hil
        · have hir : i - xs.length < ys.length := by simp only [List.length_append] at hi; omega
          rw [List.getD_append_right _ _ _ _ (by omega),
            List.getD_eq_getElem _ _ hir] at hv
          exact False.elim (hy (hv ▸ List.getElem_mem hir))

/-- Translation of a forward interval's original-array reply to an interval-local reply. -/
theorem last_forward {base : List Nat} {d : Interval} {label answer : Nat}
    (hd : d.Valid base) (hdir : d.backward = false)
    (hr : LastPosition base label d.low d.high answer) :
    LastLabel (view base d) label (if answer = 0 then 0 else answer - d.low) := by
  rcases hr with ⟨rfl, hn⟩ | ⟨hp, ha, hh, hlo, hhi, hm⟩
  · simp only [ite_true]
    left
    refine ⟨rfl, ?_⟩
    intro i hi _ _
    have hib : i < d.length := by simpa using hi
    have hb := d.position_bounds hd hib
    rw [view_getD hib]
    exact hn _ hb.2.2 hb.1 hb.2.1
  · rw [ite_eq_right (by omega)]
    have hrp : 0 < answer - d.low := by omega
    have hri : answer - d.low - 1 < d.length := by unfold Interval.length; omega
    have hre : d.position (answer - d.low - 1) = answer - 1 := by
      simp only [Interval.position, hdir, Bool.false_eq_true, ite_false]
      omega
    right
    refine ⟨hrp, by simpa using hri, ?_, by omega, by simpa using hri, ?_⟩
    · rw [view_getD hri, hre]
      exact hh
    · intro i hi hv _ _
      have hib : i < d.length := by simpa using hi
      have hb := d.position_bounds hd hib
      rw [view_getD hib] at hv
      have hmax := hm _ hb.2.2 hv hb.1 hb.2.1
      simp only [Interval.position, hdir, Bool.false_eq_true, ite_false] at hmax
      omega

/-- A reverse interval uses the first original-array occurrence as its last occurrence. -/
theorem last_backward {base : List Nat} {d : Interval} {label answer : Nat}
    (hd : d.Valid base) (hdir : d.backward = true)
    (hr : FirstPosition base label d.low d.high answer) :
    LastLabel (view base d) label (if answer = 0 then 0 else d.high - answer + 1) := by
  rcases hr with ⟨rfl, hn⟩ | ⟨hp, ha, hh, hlo, hhi, hm⟩
  · simp only [ite_true]
    left
    refine ⟨rfl, ?_⟩
    intro i hi _ _
    have hib : i < d.length := by simpa using hi
    have hb := d.position_bounds hd hib
    rw [view_getD hib]
    exact hn _ hb.2.2 hb.1 hb.2.1
  · rw [ite_eq_right (by omega)]
    have hri : d.high - answer < d.length := by unfold Interval.length; omega
    have hre : d.position (d.high - answer) = answer - 1 := by
      simp only [Interval.position, hdir, ite_true]
      omega
    right
    refine ⟨by omega, ?_, ?_, by omega, ?_, ?_⟩
    · simpa using hri
    · simp only [Nat.add_sub_cancel]
      rw [view_getD hri, hre]
      exact hh
    · simpa using hri
    · intro i hi hv _ _
      have hib : i < d.length := by simpa using hi
      have hb := d.position_bounds hd hib
      rw [view_getD hib] at hv
      have hmin := hm _ hb.2.2 hv hb.1 hb.2.1
      simp only [Interval.position, hdir, ite_true] at hmin
      unfold Interval.length at hib
      omega

def expand (base : List Nat) (ds : List Interval) : List Nat := ds.flatMap (view base)

def total (ds : List Interval) : Nat := (ds.map Interval.length).sum

@[simp] theorem expand_nil (base : List Nat) : expand base [] = [] := rfl

@[simp] theorem expand_cons (base : List Nat) (d : Interval) (ds : List Interval) :
    expand base (d :: ds) = view base d ++ expand base ds := rfl

@[simp] theorem expand_append (base : List Nat) (ds es : List Interval) :
    expand base (ds ++ es) = expand base ds ++ expand base es := by simp [expand]

@[simp] theorem expand_length (base : List Nat) (ds : List Interval) :
    (expand base ds).length = total ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [total, ih]

@[simp] theorem total_nil : total [] = 0 := rfl

@[simp] theorem total_cons (d : Interval) (ds : List Interval) :
    total (d :: ds) = d.length + total ds := rfl

theorem expand_take_step (base : List Nat) {ds : List Interval} {i : Nat}
    (hi : i < ds.length) :
    expand base (ds.take (i + 1)) = expand base (ds.take i) ++ view base ds[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, expand_append]
  simp

theorem expand_drop_step (base : List Nat) {ds : List Interval} {i : Nat}
    (hi : i < ds.length) :
    expand base (ds.drop i) = view base ds[i] ++ expand base (ds.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, expand_cons]

theorem total_take_step {ds : List Interval} {i : Nat} (hi : i < ds.length) :
    total (ds.take (i + 1)) = total (ds.take i) + ds[i].length := by
  have hh := congrArg List.length (expand_take_step [] hi)
  simpa using hh

theorem expand_split (base : List Nat) (ds : List Interval) (i : Nat) :
    expand base ds = expand base (ds.take i) ++ expand base (ds.drop i) := by
  rw [← expand_append, List.take_append_drop]

/-- Lifting a local reply past the earlier descriptors and a skipped, absent suffix. -/
theorem last_of_interval {base : List Nat} {ds : List Interval} {label answer i : Nat}
    (hi : i < ds.length) (hlast : LastLabel (view base ds[i]) label answer)
    (hp : 0 < answer) (hnone : label ∉ expand base (ds.drop (i + 1))) :
    LastLabel (expand base ds) label (total (ds.take i) + answer) := by
  rw [expand_split base ds (i + 1), expand_take_step base hi]
  simpa only [expand_length] using
    (hlast.append_right (xs := expand base (ds.take i)) hp).append_none hnone

/-- Random access by locating the descriptor that contains the requested position. -/
theorem read_interval {base : List Nat} {ds : List Interval} {target i : Nat}
    (hi : i < ds.length) (hbefore : total (ds.take i) ≤ target)
    (hlocal : target - total (ds.take i) < ds[i].length) :
    (expand base ds).getD target 0 =
      base.getD (ds[i].position (target - total (ds.take i))) 0 := by
  rw [expand_split base ds i,
    List.getD_append_right _ _ _ _ (by simpa using hbefore), expand_length,
    expand_drop_step base hi,
    List.getD_append _ _ _ _ (by simpa using hlocal), view_getD hlocal]

theorem total_le_product {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) : total ds ≤ ds.length * base.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hb := hd d (by simp)
    have ht := ih (fun e he => hd e (by simp [he]))
    simp only [total_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    unfold Interval.Valid at hb
    unfold Interval.length
    omega

end BuyAtBulkTight.Execution.CompactIntervals
