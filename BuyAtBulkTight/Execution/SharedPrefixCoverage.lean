import BuyAtBulkTight.Execution.SharedPrefixMachine

/-!
# Every requested shorter prefix is present in the executed shared tree

The local input conditions refer to the request records and the original source
array. They imply the bounds required by the machine's computed maximum table.
An actual child route witnesses each requested prefix in the tree built from that
table, including all repeated center copies used by its binary representation.
-/

namespace BuyAtBulkTight.Execution.PrefixBranch

open BuyAtBulkTight.Execution.PrefixMaximum BuyAtBulkTight.Execution.HeavyTree

private theorem mapped_limit_getD (starts : List Nat) (size : Nat) {i : Nat}
    (hi : i < starts.length) :
    (starts.map (fun start => size - start)).getD i 0 = size - starts.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

private theorem zip_bounds (size : Nat) {starts amounts : List Nat}
    (hlen : starts.length = amounts.length)
    (hbound : ∀ i < starts.length, starts.getD i 0 + amounts.getD i 0 ≤ size) :
    ∀ slot ∈ starts.zip amounts, slot.1 + slot.2 ≤ size := by
  induction starts generalizing amounts with
  | nil => simp
  | cons start starts ih =>
    cases amounts with
    | nil => simp at hlen
    | cons amount amounts =>
      have hhead : start + amount ≤ size := by simpa using hbound 0 (by simp)
      have htail : ∀ i < starts.length, starts.getD i 0 + amounts.getD i 0 ≤ size := by
        intro i hi
        simpa using hbound (i + 1) (by simp only [List.length_cons]; omega)
      have hr := ih (by simpa using hlen) htail
      simpa only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] using And.intro hhead hr

theorem maximalSlots_valid {source starts : List Nat} {requests : List (Nat × Nat)}
    (hstarts : ∀ start ∈ starts, start ≤ source.length)
    (hrequests : ∀ request ∈ requests,
      request.1 < starts.length ∧ starts.getD request.1 0 + request.2 ≤ source.length) :
    ∀ slot ∈ maximalSlots starts requests, slot.1 + slot.2 ≤ source.length := by
  let limits := starts.map (fun start => source.length - start)
  have hzero : ∀ i < (List.replicate starts.length 0).length,
      (List.replicate starts.length 0).getD i 0 ≤ limits.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi, List.getElem_replicate]
    exact Nat.zero_le _
  have hr : ∀ request ∈ requests,
      request.1 < limits.length ∧ request.2 ≤ limits.getD request.1 0 := by
    intro request hm
    have hh := hrequests request hm
    refine ⟨by simpa [limits] using hh.1, ?_⟩
    dsimp only [limits]
    rw [mapped_limit_getD starts source.length hh.1]
    omega
  have hmax := maxima_le (values := List.replicate starts.length 0) (limits := limits)
    (by simp [limits]) hzero hr
  apply zip_bounds source.length (by simp)
  intro i hi
  have hs := hstarts (starts.getD i 0) (by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi)
  have hm := hmax i (by simpa using hi)
  dsimp only [limits] at hm
  rw [mapped_limit_getD starts source.length hi] at hm
  omega

theorem maximalSlots_size_le {starts limits : List Nat} (hlen : starts.length = limits.length)
    (requests : List (Nat × Nat))
    (hrequests : ∀ request ∈ requests,
      request.1 < limits.length ∧ request.2 ≤ limits.getD request.1 0) :
    fanSize (maximalSlots starts requests) ≤ 1 + starts.length + limits.sum := by
  rw [maximalSlots_size, hlen]
  exact Nat.add_le_add_left (maximum_prefix_sum_le limits requests hrequests) _

/-- The binary fan reaches a slot by right edges, then reaches the requested
occurrence by left edges along that slot's single retained physical chain. -/
theorem fan_branch_route {source : List Nat} (label : Nat) {slots : List (Nat × Nat)}
    {i k : Nat} (hi : i < slots.length)
    (hk : k < (slice source (slots.getD i (0, 0)).1 (slots.getD i (0, 0)).2).length)
    (base : Nat) :
    Route (fan source label slots base).shape
      (List.replicate i true ++ false :: List.replicate k false)
      (List.replicate (i + 1) label ++
        (slice source (slots.getD i (0, 0)).1 (slots.getD i (0, 0)).2).take (k + 1)) := by
  induction slots generalizing i base with
  | nil => simp at hi
  | cons slot slots ih =>
    cases i with
    | zero =>
      have hh := chain_prefix_route (labels := slice source slot.1 slot.2)
        (i := k) (by simpa using hk) (base + 4)
      simpa only [fan, StoredTree.shape, List.replicate_zero, List.replicate_one,
        Nat.zero_add, List.nil_append, List.singleton_append, List.getD_cons_zero] using Route.left hh
    | succ i =>
      have htail : i < slots.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      have hh := ih htail (by simpa using hk) (base + 4 + 4 * slot.2)
      simpa only [fan, StoredTree.shape, List.replicate_succ, List.cons_append,
        List.getD_cons_succ, Nat.succ_eq_add_one] using Route.right hh

theorem maximalSlots_getD {starts : List Nat} (requests : List (Nat × Nat)) {i : Nat}
    (hi : i < starts.length) :
    (maximalSlots starts requests).getD i (0, 0) =
      (starts.getD i 0, (maxima (List.replicate starts.length 0) requests).getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi),
    List.getD_eq_getElem starts _ hi,
    List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [maximalSlots]

theorem requested_prefix_route {source starts : List Nat} {requests : List (Nat × Nat)}
    (hstarts : ∀ start ∈ starts, start ≤ source.length)
    (hrequests : ∀ request ∈ requests,
      request.1 < starts.length ∧ starts.getD request.1 0 + request.2 ≤ source.length)
    {request : Nat × Nat} (hm : request ∈ requests) (hpos : 0 < request.2)
    (label base : Nat) :
    Route (fan source label (maximalSlots starts requests) base).shape
      (List.replicate request.1 true ++ false :: List.replicate (request.2 - 1) false)
      (List.replicate (request.1 + 1) label ++ slice source (starts.getD request.1 0) request.2) := by
  have hr := hrequests request hm
  have hkey : request.1 < (maximalSlots starts requests).length := by simpa using hr.1
  have hcover := requested_prefix_le (List.replicate starts.length 0) hm (by simpa using hr.1)
  have hvalid := maximalSlots_valid hstarts hrequests
  have hslot := hvalid ((maximalSlots starts requests).getD request.1 (0, 0)) (by
    rw [List.getD_eq_getElem _ _ hkey]
    exact List.getElem_mem hkey)
  rw [maximalSlots_getD requests hr.1] at hslot
  have hk : request.2 - 1 <
      (slice source ((maximalSlots starts requests).getD request.1 (0, 0)).1
        ((maximalSlots starts requests).getD request.1 (0, 0)).2).length := by
    rw [maximalSlots_getD requests hr.1, slice_length hslot]
    omega
  have hroute := fan_branch_route label hkey hk base
  rw [maximalSlots_getD requests hr.1] at hroute
  have htake :
      (slice source (starts.getD request.1 0)
        ((maxima (List.replicate starts.length 0) requests).getD request.1 0)).take
          (request.2 - 1 + 1) = slice source (starts.getD request.1 0) request.2 := by
    simp only [slice, List.take_take, Nat.sub_add_cancel hpos]
    rw [Nat.min_eq_left hcover]
  simpa only [htake] using hroute

end BuyAtBulkTight.Execution.PrefixBranch
