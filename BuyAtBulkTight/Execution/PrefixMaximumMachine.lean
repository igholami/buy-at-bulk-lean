import BuyAtBulkTight.External.WordRAM.Std.Array

/-!
# Executed aggregation of shared prefix lengths

Every request names a branch slot and a required prefix length. The program initializes
one slot per possible branch and scans the requests once, retaining the largest length
in each slot. Repeated requests never cause repeated expansion of a prefix. The bound
on the sum of the final lengths is derived from the input path lengths, independently
of the number of requests.
-/

namespace BuyAtBulkTight.Execution.PrefixMaximum

open WordRAM WordRAM.Sep

def update (values : List Nat) (request : Nat × Nat) : List Nat :=
  values.set request.1 (max (values.getD request.1 0) request.2)

def maxima (values : List Nat) (requests : List (Nat × Nat)) : List Nat :=
  requests.foldl update values

@[simp] theorem update_length (values : List Nat) (request : Nat × Nat) :
    (update values request).length = values.length := by simp [update]

@[simp] theorem maxima_length (values : List Nat) (requests : List (Nat × Nat)) :
    (maxima values requests).length = values.length := by
  induction requests generalizing values with
  | nil => rfl
  | cons request requests ih =>
    simpa only [maxima, List.foldl_cons, update_length] using ih (update values request)

theorem maxima_append (values : List Nat) (xs ys : List (Nat × Nat)) :
    maxima values (xs ++ ys) = maxima (maxima values xs) ys := by simp [maxima, List.foldl_append]

theorem maxima_take_step (values : List Nat) (requests : List (Nat × Nat)) {i : Nat}
    (hi : i < requests.length) :
    maxima values (requests.take (i + 1)) = update (maxima values (requests.take i)) requests[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, maxima_append]
  rfl

theorem update_getD {values : List Nat} (request : Nat × Nat) {i : Nat} (hi : i < values.length) :
    (update values request).getD i 0 =
      if request.1 = i then max (values.getD i 0) request.2 else values.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [update, List.getElem_set]
  split_ifs with he
  · rw [he]
  · rw [List.getD_eq_getElem _ _ hi]

theorem update_ge {values : List Nat} (request : Nat × Nat) {i : Nat} (hi : i < values.length) :
    values.getD i 0 ≤ (update values request).getD i 0 := by
  rw [update_getD request hi]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem maxima_ge_initial (values : List Nat) (requests : List (Nat × Nat))
    {i : Nat} (hi : i < values.length) : values.getD i 0 ≤ (maxima values requests).getD i 0 := by
  induction requests generalizing values with
  | nil => exact le_rfl
  | cons request requests ih =>
    exact (update_ge request hi).trans (ih (update values request) (by simpa using hi))

/-- Every requested prefix is contained in the prefix retained for its branch slot. -/
theorem requested_prefix_le (values : List Nat) {requests : List (Nat × Nat)}
    {request : Nat × Nat} (hm : request ∈ requests) (hk : request.1 < values.length) :
    request.2 ≤ (maxima values requests).getD request.1 0 := by
  induction requests generalizing values with
  | nil => simp at hm
  | cons first rest ih =>
    rcases List.mem_cons.mp hm with he | hm
    · subst first
      have hfirst : request.2 ≤ (update values request).getD request.1 0 := by
        rw [update_getD request hk, if_pos rfl]
        exact le_max_right _ _
      exact hfirst.trans (maxima_ge_initial (update values request) rest (by simpa using hk))
    · exact ih (update values first) hm (by simpa using hk)

theorem maxima_le {values limits : List Nat} (hlen : values.length = limits.length)
    (hvalues : ∀ i < values.length, values.getD i 0 ≤ limits.getD i 0)
    {requests : List (Nat × Nat)}
    (hrequests : ∀ request ∈ requests,
      request.1 < limits.length ∧ request.2 ≤ limits.getD request.1 0) :
    ∀ i < values.length, (maxima values requests).getD i 0 ≤ limits.getD i 0 := by
  induction requests generalizing values with
  | nil => exact hvalues
  | cons request requests ih =>
    have hr := hrequests request (by simp)
    have hstep : ∀ i < (update values request).length,
        (update values request).getD i 0 ≤ limits.getD i 0 := by
      intro i hi
      have hi' : i < values.length := by simpa using hi
      rw [update_getD request hi']
      split_ifs with he
      · subst i
        exact max_le (hvalues request.1 hi') hr.2
      · exact hvalues i hi'
    have hh := ih (by simpa using hlen) hstep (fun request hm => hrequests request (by simp [hm]))
    simpa only [maxima, List.foldl_cons, update_length] using hh

private theorem sum_le_of_getD {xs ys : List Nat} (hlen : xs.length = ys.length)
    (h : ∀ i < xs.length, xs.getD i 0 ≤ ys.getD i 0) : xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x ≤ y := by simpa using h 0 (by simp)
      have ht : ∀ i < xs.length, xs.getD i 0 ≤ ys.getD i 0 := by
        intro i hi
        simpa using h (i + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.sum_cons] using Nat.add_le_add hxy (ih (by simpa using hlen) ht)

theorem maximum_prefix_sum_le (limits : List Nat) (requests : List (Nat × Nat))
    (hrequests : ∀ request ∈ requests,
      request.1 < limits.length ∧ request.2 ≤ limits.getD request.1 0) :
    (maxima (List.replicate limits.length 0) requests).sum ≤ limits.sum := by
  have hzero : ∀ i < (List.replicate limits.length 0).length,
      (List.replicate limits.length 0).getD i 0 ≤ limits.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi, List.getElem_replicate]
    exact Nat.zero_le _
  apply sum_le_of_getD (by simp)
  simpa only [maxima_length, List.length_replicate] using maxima_le (by simp) hzero hrequests

/-- The concrete branch-slot domain has one copy of each oriented input path per
level. Its total available prefix length is exactly the input length times the
number of levels; there is no center-by-arbitrary-path product in this layout. -/
def levelLimits (levels : Nat) (lengths : List Nat) : List Nat :=
  (List.replicate levels lengths).flatten

@[simp] theorem levelLimits_length (levels : Nat) (lengths : List Nat) :
    (levelLimits levels lengths).length = levels * lengths.length := by
  induction levels with
  | zero => simp [levelLimits]
  | succ levels ih => simp only [levelLimits, List.replicate_succ, List.flatten_cons,
      List.length_append, Nat.succ_mul] at *; omega

@[simp] theorem levelLimits_sum (levels : Nat) (lengths : List Nat) :
    (levelLimits levels lengths).sum = levels * lengths.sum := by
  induction levels with
  | zero => simp [levelLimits]
  | succ levels ih => simp only [levelLimits, List.replicate_succ, List.flatten_cons,
      List.sum_append, Nat.succ_mul] at *; omega

theorem level_prefix_sum_le (levels : Nat) (lengths : List Nat) (requests : List (Nat × Nat))
    (hrequests : ∀ request ∈ requests,
      request.1 < (levelLimits levels lengths).length ∧
      request.2 ≤ (levelLimits levels lengths).getD request.1 0) :
    (maxima (List.replicate (levels * lengths.length) 0) requests).sum ≤ levels * lengths.sum := by
  simpa using maximum_prefix_sum_le (levelLimits levels lengths) requests hrequests

wram_def scanRequests (keys, ends, count, table, width) {
  for i in 0 .. count {
    key := mem[keys + i]
    required := mem[ends + i]
    old := mem[table + key]
    chosen := old + (required - old)
    mem[table + key] := chosen
    key := 0
    required := 0
    old := 0
    chosen := 0
  }
  return 0
}

def scanSpec (w : Nat) : Spec (List (Nat × Nat) × List Nat) where
  pre := fun (requests, values) args => ⨆ (keys : Nat) (ends : Nat) (table : Nat),
    ⌜args = [keys, ends, requests.length, table, values.length] ∧ 1 < 2 ^ w ∧
      (∀ request ∈ requests, request.1 < values.length ∧ request.2 < 2 ^ w)⌝ *
      Assn.list keys (requests.map Prod.fst) * Assn.list ends (requests.map Prod.snd) *
      Assn.list table values
  post := fun (requests, values) args value => ⨆ (keys : Nat) (ends : Nat) (table : Nat),
    ⌜args = [keys, ends, requests.length, table, values.length] ∧ value = 0⌝ *
      Assn.list keys (requests.map Prod.fst) * Assn.list ends (requests.map Prod.snd) *
      Assn.list table (maxima values requests)

theorem scanRequests_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some scanRequests) :
    Meets w program proc ((scanSpec w).withCost fun x _ => 100 * x.1.length + 20) := by
  sep_enter ⟨requests, values⟩ with hcap hrequests
  sep_for fun i => ⟨[keys, ends, requests.length, table, values.length, i, 0, 0, 0, 0],
    i ≤ requests.length, 90 * (requests.length - i) + 2,
    [Assn.list keys (requests.map Prod.fst), Assn.list ends (requests.map Prod.snd),
      Assn.list table (maxima values (requests.take i))]⟩
  · have hv := hrequests requests[i] (List.getElem_mem hhi)
    have hk : (requests.map Prod.fst)[i]'(by simp; omega) = requests[i].1 := by simp
    have he : (requests.map Prod.snd)[i]'(by simp; omega) = requests[i].2 := by simp
    have hcurrent : (maxima values (requests.take i)).length = values.length := maxima_length _ _
    have hstep := maxima_take_step values requests hhi
    have hmax (a b : Nat) : a + (b - a) = max a b := by omega
    sep_run
    all_goals first
      | (simp_all only [hmax, hk, he, hstep, update, List.getD_eq_getElem])
      | omega
  · sep_run

wram_def buildMaximums (initializer scanner : Nat) (keys, ends, count, table, width) {
  r := initializer(table, width, 0)
  r := scanner(keys, ends, count, table, width)
  return 0
}

def maximumSpec (w : Nat) : Spec (List (Nat × Nat) × List Nat) where
  pre := (scanSpec w).pre
  post := fun (requests, old) args value => ⨆ (keys : Nat) (ends : Nat) (table : Nat),
    ⌜args = [keys, ends, requests.length, table, old.length] ∧ value = 0⌝ *
      Assn.list keys (requests.map Prod.fst) * Assn.list ends (requests.map Prod.snd) *
      Assn.list table (maxima (List.replicate old.length 0) requests)

theorem buildMaximums_meets {w : Nat} {program : Program} {proc initializer scanner : Nat}
    (hp : program.procs[proc]? = some (buildMaximums initializer scanner))
    (hi : program.procs[initializer]? = some WordRAM.Std.fill)
    (hs : program.procs[scanner]? = some scanRequests) :
    Meets w program proc ((maximumSpec w).withCost
      fun x _ => 14 * x.2.length + 100 * x.1.length + 100) := by
  have hf := WordRAM.Std.fill_meets (w := w) hi
  have hscan := scanRequests_meets (w := w) hs
  sep_enter ⟨requests, old⟩
  sep_step from (old, 0)
  sep_step from (requests, List.replicate old.length 0)
  sep_run

def maximumProgram : Program := ⟨[buildMaximums 1 2, WordRAM.Std.fill, scanRequests]⟩

theorem maximumProgram_correct (w : Nat) :
    Meets w maximumProgram 0 ((maximumSpec w).withCost
      fun x _ => 14 * x.2.length + 100 * x.1.length + 100) :=
  buildMaximums_meets (initializer := 1) (scanner := 2)
    (by simp [maximumProgram]) (by simp [maximumProgram]) (by simp [maximumProgram])

theorem maximumProgram_deterministic : maximumProgram.IsDeterministic := by
  simp [maximumProgram, Program.IsDeterministic, buildMaximums, scanRequests,
    WordRAM.Std.fill, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.PrefixMaximum
