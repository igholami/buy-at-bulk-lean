import BuyAtBulkTight.Execution.SourcePrefixRequests
import BuyAtBulkTight.Execution.IntervalTrimming

/-!
# Actual input-path interval metadata for saved arm prefixes

The selected retained path and the saved overlap position determine the interval.
Forward terminal rows use a prefix of that path, and reverse terminal rows use a
backward suffix of the same path. The value-level identity is proved for any
encoding of original vertices as machine words.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open BuyAtBulkTight.Execution.CompactIntervals

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i)

structure InputInterval (i : Fin h) where
  path : ↥(ret i).paths
  descriptor : Interval
  bounds : descriptor.low ≤ descriptor.high ∧ descriptor.high ≤ (lp.path i path.val).val.support.length

variable {lp ret}

def InputInterval.base {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) : List Nat :=
  (lp.path i d.path.val).val.support.map encode

theorem InputInterval.valid {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) :
    d.descriptor.Valid (d.base encode) := by
  simpa only [Interval.Valid, InputInterval.base, List.length_map] using d.bounds

def InputInterval.view {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) : List Nat :=
  CompactIntervals.view (d.base encode) d.descriptor

def InputInterval.reverse {i : Fin h} (d : InputInterval lp ret i) : InputInterval lp ret i :=
  ⟨d.path, d.descriptor.reverse, d.bounds⟩

def InputInterval.trimLast {i : Fin h} (d : InputInterval lp ret i) : InputInterval lp ret i :=
  ⟨d.path, d.descriptor.trimLast, by
    have hh := d.descriptor.trimLast_valid (d.valid (fun _ => 0))
    simpa only [Interval.Valid, InputInterval.base, List.length_map] using hh⟩

theorem InputInterval.view_reverse {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) :
    d.reverse.view encode = (d.view encode).reverse :=
  CompactIntervals.view_reverse (d.valid encode)

theorem InputInterval.view_trimLast {i : Fin h} (d : InputInterval lp ret i) (encode : V → Nat) :
    d.trimLast.view encode = (d.view encode).dropLast :=
  CompactIntervals.view_trimLast (d.valid encode)

def InputInterval.prefix {i : Fin h} (p : ↥(ret i).paths) (backward : Bool)
    (count : Nat) (hc : count ≤ (lp.path i p.val).val.support.length) : InputInterval lp ret i :=
  ⟨p, if backward then ⟨(lp.path i p.val).val.support.length - count,
        (lp.path i p.val).val.support.length, true⟩ else ⟨0, count, false⟩, by
      cases backward <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩

theorem InputInterval.view_prefix {i : Fin h} (p : ↥(ret i).paths) (backward : Bool)
    (count : Nat) (hc : count ≤ (lp.path i p.val).val.support.length) (encode : V → Nat) :
    (InputInterval.prefix p backward count hc).view encode =
      ((if backward then (lp.path i p.val).val.support.reverse else (lp.path i p.val).val.support).take count).map encode := by
  cases backward
  · change CompactIntervals.view ((lp.path i p.val).val.support.map encode) ⟨0, count, false⟩ = _
    rw [CompactIntervals.view_prefix _ (by simpa only [List.length_map] using hc)]
    simp
  · change CompactIntervals.view ((lp.path i p.val).val.support.map encode)
        ⟨(lp.path i p.val).val.support.length - count, (lp.path i p.val).val.support.length, true⟩ = _
    have hh := CompactIntervals.view_reverse_prefix ((lp.path i p.val).val.support.map encode)
      (count := count) (by simpa only [List.length_map] using hc)
    simpa using hh

def InputInterval.whole {i : Fin h} (p : ↥(ret i).paths) : InputInterval lp ret i :=
  ⟨p, ⟨0, (lp.path i p.val).val.support.length, false⟩, Nat.zero_le _, le_rfl⟩

theorem InputInterval.view_whole {i : Fin h} (p : ↥(ret i).paths) (encode : V → Nat) :
    (whole p).view encode = (lp.path i p.val).val.support.map encode := by
  simpa only [InputInterval.view, InputInterval.whole, InputInterval.base, List.length_map] using
    CompactIntervals.view_whole ((lp.path i p.val).val.support.map encode)

variable (lp ret) (base : ℝ)

theorem activeWalk_support_oriented {j : Nat} (r : ActiveRow lp ret base j) (p : P r.1.val) :
    (activeWalk lp ret base r p).support =
      if r.2 then (lp.path r.1.val p).val.support.reverse else (lp.path r.1.val p).val.support := by
  rcases r with ⟨i, side⟩
  cases side
  · rfl
  · exact SimpleGraph.Walk.support_reverse _

def ArmRecipe.sourceInterval {j : Nat} {r c : ActiveRow lp ret base j} {bought : Finset V}
    (recipe : ArmRecipe (activePaths lp ret base) (activeSource lp ret base) (activeTarget lp ret base)
      (activeWalk lp ret base) lp.buying (buyingLevel base j) bought r c) :
    InputInterval lp ret r.1.val :=
  let request := recipe.sourceRequirement (activeDefault lp ret base)
  InputInterval.prefix request.1 r.2 request.2
    ((recipe.sourceRequirement_spec (activeDefault lp ret base)).2.2.trans_eq
      (activeWalk_support_length lp ret base r request.1.val))

theorem ArmRecipe.sourceInterval_view {j : Nat} {r c : ActiveRow lp ret base j} {bought : Finset V}
    (recipe : ArmRecipe (activePaths lp ret base) (activeSource lp ret base) (activeTarget lp ret base)
      (activeWalk lp ret base) lp.buying (buyingLevel base j) bought r c) (encode : V → Nat) :
    (recipe.sourceInterval lp ret base).view encode = recipe.sourcePrefix.support.map encode := by
  dsimp only [sourceInterval, activePaths]
  rw [InputInterval.view_prefix, (recipe.sourceRequirement_spec (activeDefault lp ret base)).1,
    activeWalk_support_oriented]

end BuyAtBulkTight.Execution.CenterPrefix
