import BuyAtBulkTight.Execution.RationalSortKeys
import BuyAtBulkTight.External.WordRAM.Std.Array

/-!
# Executed denominator clearing for exact rational record sorting

Both passes read the actual numerator/denominator arrays. The first multiplies
all positive denominators; the second divides that product exactly and writes
the scaled numerators. Bounds on every intermediate product are proved from the
complete input product, not stipulated per iteration.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

wram_def multiplyDenominators (source, count) {
  product := 1
  for i in 0 .. count {
    product := product * mem[source + i]
  }
  return product
}

def denominatorProductSpec (w : Nat) : Spec (List Nat) where
  pre := fun ds args => ⨆ source : Nat,
    ⌜args = [source, ds.length] ∧ (∀ d ∈ ds, 0 < d) ∧ ds.prod < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source ds
  post := fun ds args value => ⨆ source : Nat,
    ⌜args = [source, ds.length] ∧ value = ds.prod⌝ * Assn.list source ds

theorem product_take_step {ds : List Nat} {i : Nat} (hi : i < ds.length) :
    (ds.take (i + 1)).prod = (ds.take i).prod * ds[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.prod_append, List.prod_singleton]

theorem multiplyDenominators_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some multiplyDenominators) :
    Meets w program proc ((denominatorProductSpec w).withCost fun ds _ => 30 * ds.length + 20) := by
  sep_enter ds with hpositive hproduct hcap
  sep_step
  sep_for fun i => ⟨[source, ds.length, (ds.take i).prod, i],
    i ≤ ds.length, 20 * (ds.length - i) + 5, [Assn.list source ds]⟩
  · have hstep := product_take_step hhi
    have hroom := (product_take_le hpositive (i + 1)).trans_lt hproduct
    rw [hstep] at hroom
    sep_run
  · sep_run

wram_def scaleRationals (nums, denoms, count, common, out) {
  for i in 0 .. count {
    mem[out + i] := mem[nums + i] * (common / mem[denoms + i])
  }
  return 0
}

def scaleRationalsSpec (w : Nat) : Spec (List Fraction × List Nat) where
  pre := fun (qs, old) args => ⨆ (nums : Nat) (denoms : Nat) (out : Nat),
    ⌜args = [nums, denoms, qs.length, commonDenominator qs, out] ∧ old.length = qs.length ∧
      (∀ q ∈ qs, scaled qs q < 2 ^ w) ∧ 2 < 2 ^ w⌝ *
      Assn.list nums (numerators qs) * Assn.list denoms (denominators qs) * Assn.list out old
  post := fun (qs, _) args value => ⨆ (nums : Nat) (denoms : Nat) (out : Nat),
    ⌜args = [nums, denoms, qs.length, commonDenominator qs, out] ∧ value = 0⌝ *
      Assn.list nums (numerators qs) * Assn.list denoms (denominators qs) * Assn.list out (scaledList qs)

theorem scaleRationals_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some scaleRationals) :
    Meets w program proc ((scaleRationalsSpec w).withCost fun input _ => 40 * input.1.length + 20) := by
  sep_enter ⟨qs, old⟩ with hlen hscaled hcap
  have hnl : (numerators qs).length = qs.length := by simp [numerators]
  have hdl : (denominators qs).length = qs.length := by simp [denominators]
  have hsl := scaledList_length qs
  sep_for fun i => ⟨[nums, denoms, qs.length, commonDenominator qs, out, i],
    i ≤ qs.length, 30 * (qs.length - i) + 5,
    [Assn.list nums (numerators qs), Assn.list denoms (denominators qs),
      Assn.list out ((scaledList qs).take i ++ old.drop i)]⟩
  · have hnum : (numerators qs)[i]'(by omega) = qs[i].numerator := by simp [numerators]
    have hden : (denominators qs)[i]'(by omega) = qs[i].denominator := by simp [denominators]
    have hbound : qs[i].numerator * (commonDenominator qs / qs[i].denominator) < 2 ^ w :=
      hscaled qs[i] (List.getElem_mem hhi)
    have hvalue : (scaledList qs)[i]'(by omega) =
        (numerators qs)[i] * (commonDenominator qs / (denominators qs)[i]) := by
      simp [scaledList, scaled, numerators, denominators]
    have hset := WordRAM.Std.set_take_append_drop (Y := old) (by simpa using hhi) (by omega) hvalue
    sep_run
    all_goals try simpa only [hnum, hden] using hbound
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

def normalizationProgram : Program := ⟨[multiplyDenominators, scaleRationals]⟩

theorem normalizationProduct_correct (w : Nat) :
    Meets w normalizationProgram 0 ((denominatorProductSpec w).withCost fun ds _ => 30 * ds.length + 20) :=
  multiplyDenominators_meets (by simp [normalizationProgram])

theorem normalizationScale_correct (w : Nat) :
    Meets w normalizationProgram 1 ((scaleRationalsSpec w).withCost fun input _ => 40 * input.1.length + 20) :=
  scaleRationals_meets (by simp [normalizationProgram])

theorem normalizationProgram_deterministic : normalizationProgram.IsDeterministic := by
  simp [normalizationProgram, Program.IsDeterministic, multiplyDenominators, scaleRationals,
    forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.ExactRational
