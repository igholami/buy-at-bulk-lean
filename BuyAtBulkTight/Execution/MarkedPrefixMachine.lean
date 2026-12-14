import BuyAtBulkTight.Execution.ThresholdPrefixArithmetic

/-!
# Executed marked-prefix lengths with literal source provenance

The procedure reads the next original vertex exactly while the remaining
threshold is positive, then subtracts its entire price. Saturating natural
subtraction stops the next call after a crossing. The returned prefix length
therefore includes the crossing vertex and describes a prefix of the unchanged
source array. The bound charges every recursive call and array access.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

wram_def scanMarkedPrefix (self : Nat) (prices, source, count, target, factor) {
  if count == 0 { return 0 }
  if target == 0 { return 0 }
  price := mem[prices + mem[source]] * factor
  remaining := self(prices, source + 1, count - 1, target - price, factor)
  return remaining + 1
}

def markedPrefixSpec (w : Nat) : Spec (List Nat × List Nat × Nat × Nat) where
  pre := fun (prices, path, target, factor) args => ⨆ (p : Nat) (source : Nat),
    ⌜args = [p, source, path.length, target, factor] ∧
      (∀ v ∈ path, v < prices.length) ∧ pathIntegerCost prices path * factor < 2 ^ w ∧
      source + path.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list p prices * Assn.list source path
  post := fun (prices, path, target, factor) args kept => ⨆ (p : Nat) (source : Nat),
    ⌜args = [p, source, path.length, target, factor] ∧
      kept = (integerThresholdPrefix (fun v => prices.getD v 0 * factor) target path).length⌝ *
      Assn.list p prices * Assn.list source path

theorem scanMarkedPrefix_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some (scanMarkedPrefix proc)) :
    Meets w program proc ((markedPrefixSpec w).withCost fun input _ => 80 * input.2.1.length + 40) := by
  refine meets_of_below (fun input _ => input.2.1.length) hp fun N hN => ?_
  sep_enter ⟨prices, path, target, factor⟩ with hsmall hvalid htotal hsource hcap
  cases path with
  | nil =>
    simp only [markedPrefixSpec, Spec.withCost, Spec.below, integerThresholdPrefix,
      List.length_nil, Assn.list_nil]
    sep_run
  | cons v path =>
    have hv : v < prices.length := hvalid v (by simp)
    have hvs : ∀ u ∈ path, u < prices.length := fun u hu => hvalid u (by simp [hu])
    have hget : prices.getD v 0 = prices[v] := List.getD_eq_getElem prices 0 hv
    have hcost : pathIntegerCost prices (v :: path) = prices[v] + pathIntegerCost prices path := by
      simp only [pathIntegerCost, pathIntegerValues, List.map_cons, List.sum_cons, hget]
    have hhead : prices[v] * factor < 2 ^ w := by rw [hcost, Nat.add_mul] at htotal; omega
    have htail : pathIntegerCost prices path * factor < 2 ^ w := by rw [hcost, Nat.add_mul] at htotal; omega
    have hkept : (integerThresholdPrefix (fun v => prices.getD v 0 * factor)
      (target - prices[v] * factor) path).length ≤ path.length := integerThresholdPrefix_length_le _ _ _
    by_cases hz : target = 0
    · subst target
      simp only [markedPrefixSpec, Spec.withCost, Spec.below, integerThresholdPrefix_zero,
        List.length_nil, List.length_cons, Assn.list_cons]
      sep_run
    · simp only [markedPrefixSpec, Spec.withCost, Spec.below, integerThresholdPrefix,
        hz, ite_false, List.length_cons, Assn.list_cons, hget]
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step from (prices, path, target - prices[v] * factor, factor)
      sep_run

def markedPrefixProgram : Program := ⟨[scanMarkedPrefix 0]⟩

theorem markedPrefixProgram_correct (w : Nat) :
    Meets w markedPrefixProgram 0
      ((markedPrefixSpec w).withCost fun input _ => 80 * input.2.1.length + 40) :=
  scanMarkedPrefix_meets (by simp [markedPrefixProgram])

theorem markedPrefixProgram_deterministic : markedPrefixProgram.IsDeterministic := by
  simp [markedPrefixProgram, Program.IsDeterministic, scanMarkedPrefix, Stmt.NoRand]

end BuyAtBulkTight.Execution.ExactRational
