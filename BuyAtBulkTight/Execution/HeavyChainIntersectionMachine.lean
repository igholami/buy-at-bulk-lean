import BuyAtBulkTight.Execution.HeavyTreeCommonAncestor
import BuyAtBulkTight.Execution.HeavyChainQueryMachine
import BuyAtBulkTight.External.WordRAM.Sep.Tactic

/-!
# Executed common-ancestor queries on the collected chain records

The two nested loops inspect pairs of intervals, not pairs of expanded vertices.
For actual heavy-tree roots there are logarithmically many intervals on each side.
Saturated natural subtraction implements minimum and maximum using ordinary machine
instructions, so no geometric or LCA oracle occurs in the execution theorem.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

theorem encode_getD_low {ds : List Interval} {i : Nat} (hi : i < ds.length) :
    (encode ds).getD (3 * i) 0 = (ds.getD i default).low := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [encode]
    | succ i =>
      change ([d.low, d.high, if d.backward then 1 else 0] ++ encode ds).getD (3 * (i + 1)) 0 = _
      rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
      simpa only [List.length_cons, List.length_nil, List.getD_cons_succ,
        show 3 * (i + 1) - (1 + (1 + (1 + 0))) = 3 * i by omega] using ih (by simpa using hi)

theorem encode_getD_high {ds : List Interval} {i : Nat} (hi : i < ds.length) :
    (encode ds).getD (3 * i + 1) 0 = (ds.getD i default).high := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [encode]
    | succ i =>
      change ([d.low, d.high, if d.backward then 1 else 0] ++ encode ds).getD (3 * (i + 1) + 1) 0 = _
      rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
      simpa only [List.length_cons, List.length_nil, List.getD_cons_succ,
        show 3 * (i + 1) + 1 - (1 + (1 + (1 + 0))) = 3 * i + 1 by omega] using ih (by simpa using hi)

theorem encode_getElem_low {ds : List Interval} {i : Nat} (hi : i < ds.length) :
    (encode ds)[3 * i]'(by rw [encode_length]; omega) = ds[i].low := by
  have hh := encode_getD_low hi
  have hb : 3 * i < (encode ds).length := by rw [encode_length]; omega
  rw [List.getD_eq_getElem (encode ds) 0 hb, List.getD_eq_getElem ds default hi] at hh
  exact hh

theorem encode_getElem_high {ds : List Interval} {i : Nat} (hi : i < ds.length) :
    (encode ds)[3 * i + 1]'(by rw [encode_length]; omega) = ds[i].high := by
  have hh := encode_getD_high hi
  have hb : 3 * i + 1 < (encode ds).length := by rw [encode_length]; omega
  rw [List.getD_eq_getElem (encode ds) 0 hb, List.getD_eq_getElem ds default hi] at hh
  exact hh

theorem max_sub_formula (a b : Nat) : a + (b - a) = max a b := by omega

theorem min_sub_formula (a b : Nat) : a - (a - b) = min a b := by omega

theorem overlap_formula (d e : Interval) :
    (d.high - (d.high - e.high)) *
      (if d.low + (e.low - d.low) < d.high - (d.high - e.high) then 1 else 0) =
      overlap d e := by
  rw [max_sub_formula, min_sub_formula]
  unfold overlap
  split <;> simp_all

theorem rowMaximum_append (d : Interval) (xs ys : List Interval) :
    rowMaximum d (xs ++ ys) = max (rowMaximum d xs) (rowMaximum d ys) := by
  induction xs with
  | nil => simp [rowMaximum]
  | cons e xs ih => simp [rowMaximum, ih, max_assoc]

theorem intersectionMaximum_append (xs ys es : List Interval) :
    intersectionMaximum (xs ++ ys) es = max (intersectionMaximum xs es) (intersectionMaximum ys es) := by
  induction xs with
  | nil => simp [intersectionMaximum]
  | cons d xs ih => simp [intersectionMaximum, ih, max_assoc]

theorem rowMaximum_take_step (d : Interval) {es : List Interval} {i : Nat} (hi : i < es.length) :
    rowMaximum d (es.take (i + 1)) = max (rowMaximum d (es.take i)) (overlap d es[i]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, rowMaximum_append]
  simp [rowMaximum]

theorem intersectionMaximum_take_step {ds es : List Interval} {i : Nat} (hi : i < ds.length) :
    intersectionMaximum (ds.take (i + 1)) es =
      max (intersectionMaximum (ds.take i) es) (rowMaximum ds[i] es) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, intersectionMaximum_append]
  simp [intersectionMaximum]

theorem overlap_lt {d e : Interval} {bound : Nat} (hb : 0 < bound) (he : e.high < bound) :
    overlap d e < bound := by
  unfold overlap
  split <;> omega

theorem rowMaximum_lt {d : Interval} {es : List Interval} {bound : Nat}
    (hb : 0 < bound) (he : ∀ e ∈ es, e.high < bound) : rowMaximum d es < bound := by
  induction es with
  | nil => exact hb
  | cons e es ih =>
    exact max_lt (overlap_lt hb (he e (by simp))) (ih (fun e hm => he e (by simp [hm])))

theorem intersectionMaximum_lt {ds es : List Interval} {bound : Nat}
    (hb : 0 < bound) (he : ∀ e ∈ es, e.high < bound) : intersectionMaximum ds es < bound := by
  induction ds with
  | nil => exact hb
  | cons d ds ih => exact max_lt (rowMaximum_lt hb he) ih

wram_def scanRow (a, n, fromLow, fromHigh) {
  best := 0
  for i in 0 .. n {
    otherLow := mem[a + 3 * i]
    otherHigh := mem[a + 3 * i + 1]
    lower := fromLow + (otherLow - fromLow)
    upper := fromHigh - (fromHigh - otherHigh)
    candidate := upper * (lower < upper)
    best := best + (candidate - best)
    otherLow := 0
    otherHigh := 0
    lower := 0
    upper := 0
    candidate := 0
  }
  return best
}

def rowSpec (w : Nat) : Spec (Interval × List Interval) where
  pre := fun (d, es) args => ⨆ (a : Nat),
    ⌜args = [a, es.length, d.low, d.high] ∧ a + 3 * es.length < 2 ^ w ∧
      d.low < 2 ^ w ∧ d.high < 2 ^ w ∧
      (∀ e ∈ es, e.low < 2 ^ w ∧ e.high < 2 ^ w) ∧ 3 < 2 ^ w⌝ * Assn.list a (encode es)
  post := fun (d, es) args value => ⨆ (a : Nat),
    ⌜args = [a, es.length, d.low, d.high] ∧ value = rowMaximum d es⌝ * Assn.list a (encode es)

theorem scanRow_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some scanRow) :
    Meets w program proc ((rowSpec w).withCost fun x _ => 100 * x.2.length + 30) := by
  sep_enter ⟨d, es⟩ with hroom hlow hhigh hvalues hcap
  sep_step
  sep_for fun i => ⟨[a, es.length, d.low, d.high, rowMaximum d (es.take i), i, 0, 0, 0, 0, 0],
    i ≤ es.length, 80 * (es.length - i) + 2, [Assn.list a (encode es)]⟩
  · have hi0 : 3 * i < (encode es).length := by rw [encode_length]; omega
    have hi1 : 3 * i + 1 < (encode es).length := by rw [encode_length]; omega
    have hv := hvalues es[i] (List.getElem_mem hhi)
    have hreadlow := encode_getElem_low hhi
    have hreadhigh := encode_getElem_high hhi
    have hmax : d.low + (es[i].low - d.low) < 2 ^ w := by
      rw [max_sub_formula]
      exact max_lt hlow hv.1
    have hmin : d.high - (d.high - es[i].high) < 2 ^ w := by
      rw [min_sub_formula]
      exact (Nat.min_le_left _ _).trans_lt hhigh
    have hcand := overlap_lt (d := d) (Nat.two_pow_pos w) hv.2
    have hbest := rowMaximum_lt (d := d) (Nat.two_pow_pos w)
      (fun e he => (hvalues e (List.mem_of_mem_take he)).2 : ∀ e ∈ es.take i, e.high < 2 ^ w)
    have hupdate : rowMaximum d (es.take i) +
        (overlap d es[i] - rowMaximum d (es.take i)) = rowMaximum d (es.take (i + 1)) := by
      rw [max_sub_formula, rowMaximum_take_step d hhi]
    have hupdateBound : rowMaximum d (es.take i) +
        (overlap d es[i] - rowMaximum d (es.take i)) < 2 ^ w := by
      rw [max_sub_formula]
      exact max_lt hbest hcand
    sep_run
    all_goals simp_all only [overlap_formula, hreadlow, hreadhigh, hupdate]
  · sep_run

wram_def scanPairs (row : Nat) (a, m, b, n) {
  best := 0
  for i in 0 .. m {
    low := mem[a + 3 * i]
    high := mem[a + 3 * i + 1]
    candidate := row(b, n, low, high)
    best := best + (candidate - best)
    low := 0
    high := 0
    candidate := 0
  }
  return best
}

def intersectionSpec (w : Nat) : Spec (List Interval × List Interval) where
  pre := fun (ds, es) args => ⨆ (a : Nat) (b : Nat),
    ⌜args = [a, ds.length, b, es.length] ∧ a + 3 * ds.length < 2 ^ w ∧
      b + 3 * es.length < 2 ^ w ∧
      (∀ d ∈ ds, d.low < 2 ^ w ∧ d.high < 2 ^ w) ∧
      (∀ e ∈ es, e.low < 2 ^ w ∧ e.high < 2 ^ w) ∧ 3 < 2 ^ w⌝ *
      Assn.list a (encode ds) * Assn.list b (encode es)
  post := fun (ds, es) args value => ⨆ (a : Nat) (b : Nat),
    ⌜args = [a, ds.length, b, es.length] ∧ value = intersectionMaximum ds es⌝ *
      Assn.list a (encode ds) * Assn.list b (encode es)

theorem scanPairs_meets {w : Nat} {program : Program} {proc row : Nat}
    (hp : program.procs[proc]? = some (scanPairs row))
    (hrow : program.procs[row]? = some scanRow) :
    Meets w program proc ((intersectionSpec w).withCost
      fun x _ => x.1.length * (100 * x.2.length + 130) + 30) := by
  have hr := scanRow_meets (w := w) hrow
  sep_enter ⟨ds, es⟩ with hroomD hroomE hvaluesD hvaluesE hcap
  sep_step
  sep_for fun i => ⟨[a, ds.length, b, es.length, intersectionMaximum (ds.take i) es, i, 0, 0, 0],
    i ≤ ds.length, (100 * es.length + 100) * (ds.length - i) + 2,
    [Assn.list a (encode ds), Assn.list b (encode es)]⟩
  · have hi0 : 3 * i < (encode ds).length := by rw [encode_length]; omega
    have hi1 : 3 * i + 1 < (encode ds).length := by rw [encode_length]; omega
    have hv := hvaluesD ds[i] (List.getElem_mem hhi)
    have hreadlow := encode_getElem_low hhi
    have hreadhigh := encode_getElem_high hhi
    have hcand := rowMaximum_lt (d := ds[i]) (Nat.two_pow_pos w)
      (fun e he => (hvaluesE e he).2)
    have hbest := intersectionMaximum_lt (ds := ds.take i) (Nat.two_pow_pos w)
      (fun e he => (hvaluesE e he).2)
    have hupdate : intersectionMaximum (ds.take i) es +
        (rowMaximum ds[i] es - intersectionMaximum (ds.take i) es) =
          intersectionMaximum (ds.take (i + 1)) es := by
      rw [max_sub_formula, intersectionMaximum_take_step hhi]
    have hupdateBound : intersectionMaximum (ds.take i) es +
        (rowMaximum ds[i] es - intersectionMaximum (ds.take i) es) < 2 ^ w := by
      rw [max_sub_formula]
      exact max_lt hbest hcand
    sep_step
    sep_step
    sep_step from (ds[i], es)
    sep_run
  · sep_run

def intersectionProgram : Program := ⟨[scanPairs 1, scanRow]⟩

theorem intersectionProgram_correct (w : Nat) :
    Meets w intersectionProgram 0 ((intersectionSpec w).withCost
      fun x _ => x.1.length * (100 * x.2.length + 130) + 30) :=
  scanPairs_meets (row := 1) (by simp [intersectionProgram]) (by simp [intersectionProgram])

theorem intersectionProgram_deterministic : intersectionProgram.IsDeterministic := by
  simp [intersectionProgram, Program.IsDeterministic, scanPairs, scanRow, forRange, forUp, Stmt.NoRand]

/-- The fixed-tree output contract names the actual physical common ancestor. -/
def ancestorSpec (w : Nat) (tree : Tree) (fromSteps toSteps : List Bool) : Spec Unit where
  pre := fun _ args => (intersectionSpec w).pre
    (descriptors tree fromSteps, descriptors tree toSteps) args
  post := fun _ args value => ⨆ (a : Nat) (b : Nat),
    ⌜args = [a, (descriptors tree fromSteps).length, b, (descriptors tree toSteps).length] ∧
      value = commonAncestor tree fromSteps toSteps 0 + 1⌝ *
      Assn.list a (encode (descriptors tree fromSteps)) *
      Assn.list b (encode (descriptors tree toSteps))

/-- The executed pair scan computes the true branch point in quadratic logarithmic
time. The bound is obtained from the two actual constructed tree-route lists. -/
theorem ancestorProgram_correct {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree) (w : Nat) :
    Meets w intersectionProgram 0 ((ancestorSpec w tree fromSteps toSteps).withCost
      fun _ _ => 230 * (Nat.log 2 tree.numNodes + 1) ^ 2 + 30) := by
  obtain ⟨body, hbody, hcorrect⟩ := intersectionProgram_correct w
  have hs : Meets w intersectionProgram 0 ((ancestorSpec w tree fromSteps toSteps).withCost
      fun _ _ => (descriptors tree fromSteps).length *
        (100 * (descriptors tree toSteps).length + 130) + 30) := by
    refine ⟨body, hbody, fun _ args => ?_⟩
    simpa only [ancestorSpec, intersectionSpec, Spec.withCost,
      intersectionMaximum_commonAncestor fromRoute toRoute] using
      hcorrect (descriptors tree fromSteps, descriptors tree toSteps) args
  apply hs.withCost_mono
  intro _ _
  have hf := descriptors_count_log fromRoute heavy
  have ht := descriptors_count_log toRoute heavy
  have hh := Nat.mul_le_mul hf (Nat.add_le_add_right (Nat.mul_le_mul_left 100 ht) 130)
  nlinarith [Nat.zero_le (Nat.log 2 tree.numNodes)]

end BuyAtBulkTight.Execution.HeavyTree.Chain
