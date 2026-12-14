import BuyAtBulkTight.Execution.IntervalTransport

/-!
# Prefixes and endpoint removal in the actual interval representation

These operations change only the three words of an interval descriptor. Their
semantics are exact list identities, in both orientations. In particular dropping
the shared endpoint of two path supports needs no materialization of either path.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

def Interval.takeFront (count : Nat) (d : Interval) : Interval :=
  if d.backward then ⟨d.high - count, d.high, true⟩
  else ⟨d.low, d.low + count, false⟩

theorem Interval.takeFront_length {d : Interval} {count : Nat}
    (hc : count ≤ d.length) : (d.takeFront count).length = count := by
  unfold Interval.takeFront Interval.length at *
  split <;> simp only [Interval.length] <;> omega

theorem Interval.takeFront_valid {base : List Nat} {d : Interval}
    (hd : d.Valid base) {count : Nat} (hc : count ≤ d.length) :
    (d.takeFront count).Valid base := by
  unfold Interval.takeFront
  unfold Interval.Valid at hd ⊢
  unfold Interval.length at hc
  split <;> simp only <;> omega

theorem Interval.takeFront_position {d : Interval} {count i : Nat}
    (hc : count ≤ d.length) (hi : i < count) :
    (d.takeFront count).position i = d.position i := by
  unfold Interval.takeFront Interval.position
  cases d.backward <;> rfl

theorem view_takeFront {base : List Nat} {d : Interval}
    (hd : d.Valid base) {count : Nat} (hc : count ≤ d.length) :
    view base (d.takeFront count) = (view base d).take count := by
  apply List.ext_getElem
  · simp only [view_length, Interval.takeFront_length hc, List.length_take]
    omega
  · intro i hi hi'
    have hic : i < count := by simpa only [view_length, Interval.takeFront_length hc] using hi
    have hid : i < d.length := by omega
    rw [← List.getD_eq_getElem _ 0 hi, view_getD (by simpa only [Interval.takeFront_length hc] using hic),
      Interval.takeFront_position hc hic, List.getElem_take,
      ← List.getD_eq_getElem _ 0 (by simpa using hid), view_getD hid]

def Interval.trimLast (d : Interval) : Interval := d.takeFront (d.length - 1)

theorem Interval.trimLast_valid {base : List Nat} {d : Interval}
    (hd : d.Valid base) : d.trimLast.Valid base :=
  d.takeFront_valid hd (Nat.sub_le _ _)

@[simp] theorem Interval.trimLast_length (d : Interval) :
    d.trimLast.length = d.length - 1 := d.takeFront_length (Nat.sub_le _ _)

theorem view_trimLast {base : List Nat} {d : Interval} (hd : d.Valid base) :
    view base d.trimLast = (view base d).dropLast := by
  rw [Interval.trimLast, view_takeFront hd (Nat.sub_le _ _)]
  rw [List.dropLast_eq_take]
  simp

theorem view_whole (base : List Nat) : view base ⟨0, base.length, false⟩ = base := by
  apply List.ext_getElem
  · simp [Interval.length]
  · intro i hi hi'
    rw [← List.getD_eq_getElem _ 0 hi, view_getD (by simpa using hi)]
    simp only [Interval.position, Bool.false_eq_true, ite_false, Nat.zero_add]
    exact List.getD_eq_getElem _ _ hi'

theorem view_prefix (base : List Nat) {count : Nat} (hc : count ≤ base.length) :
    view base ⟨0, count, false⟩ = base.take count := by
  have hd : (⟨0, base.length, false⟩ : Interval).Valid base := ⟨Nat.zero_le _, le_rfl⟩
  have hh := view_takeFront hd (count := count) (by simpa only [Interval.length, Nat.sub_zero] using hc)
  simpa only [Interval.takeFront, Bool.false_eq_true, ite_false, Nat.zero_add, view_whole] using hh

theorem view_reverse_prefix (base : List Nat) {count : Nat} (hc : count ≤ base.length) :
    view base ⟨base.length - count, base.length, true⟩ = base.reverse.take count := by
  have hd : (⟨0, base.length, true⟩ : Interval).Valid base := ⟨Nat.zero_le _, le_rfl⟩
  have hh := view_takeFront hd (count := count) (by simpa only [Interval.length, Nat.sub_zero] using hc)
  have he : view base ⟨0, base.length, true⟩ = base.reverse := by
    change view base (⟨0, base.length, false⟩ : Interval).reverse = base.reverse
    rw [view_reverse (show (⟨0, base.length, false⟩ : Interval).Valid base from ⟨Nat.zero_le _, le_rfl⟩),
      view_whole]
  simpa only [Interval.takeFront, ite_true, he] using hh

end BuyAtBulkTight.Execution.CompactIntervals
