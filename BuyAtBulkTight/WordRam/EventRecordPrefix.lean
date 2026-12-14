import BuyAtBulkTight.WordRam.GeneratedEventAveraging

/-! Prefix invariants for the machine pass that constructs five event records
per request.  They describe the actual concatenated records and the running
sum of the computed minimum masses. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def eventRecordPrefix {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) (i : ℕ) : List ShiftEvent :=
  ((List.ofFn fun j => requestEvents (d j) (n j)).take i).flatten

def eventBasePrefix {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) (i : ℕ) : ℕ :=
  ((List.ofFn fun j => requestBaseMass (d j) (n j)).take i).sum

@[simp] theorem eventRecordPrefix_zero {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) :
    eventRecordPrefix d n 0 = [] := rfl

@[simp] theorem eventBasePrefix_zero {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) :
    eventBasePrefix d n 0 = 0 := rfl

theorem eventRecordPrefix_succ {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (i : ℕ) (index : i < h) :
    eventRecordPrefix d n (i + 1) =
      eventRecordPrefix d n i ++ requestEvents (d ⟨i, index⟩) (n ⟨i, index⟩) := by
  unfold eventRecordPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using index)]
  simp only [List.getElem_ofFn, Option.toList_some, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]

theorem eventBasePrefix_succ {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (i : ℕ) (index : i < h) :
    eventBasePrefix d n (i + 1) =
      eventBasePrefix d n i + requestBaseMass (d ⟨i, index⟩) (n ⟨i, index⟩) := by
  unfold eventBasePrefix
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using index)]
  simp only [List.getElem_ofFn, Option.toList_some, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

theorem eventRecordPrefix_length {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (i : ℕ) (index : i ≤ h) : (eventRecordPrefix d n i).length = 5 * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [eventRecordPrefix_succ d n i (by omega), List.length_append,
      ih (by omega), requestEvents_length]
    omega

theorem eventRecordPrefix_finish {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) :
    eventRecordPrefix d n h = periodicEvents d n := by
  unfold eventRecordPrefix periodicEvents
  rw [List.take_of_length_le (by simp)]

theorem eventBasePrefix_finish {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) :
    eventBasePrefix d n h = periodicBaseMass d n := by
  unfold eventBasePrefix periodicBaseMass
  rw [List.take_of_length_le (by simp), List.sum_ofFn]

theorem eventBasePrefix_le {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) (i : ℕ) :
    eventBasePrefix d n i ≤ periodicBaseMass d n := by
  have identity := List.sum_take_add_sum_drop (List.ofFn fun j => requestBaseMass (d j) (n j)) i
  rw [List.sum_ofFn] at identity
  change _ ≤ ∑ j, requestBaseMass (d j) (n j)
  unfold eventBasePrefix
  omega

#print axioms eventRecordPrefix_succ
#print axioms eventBasePrefix_le

end BuyAtBulkTight.WordRam
