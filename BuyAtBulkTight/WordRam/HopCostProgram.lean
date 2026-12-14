import BuyAtBulkTight.WordRam.DijkstraHopCost
import BuyAtBulkTight.External.WordRAM.Std.Array

/-! The actual linear-time cost-table transformation used before Dijkstra.
Each output cell is the original integer cost times one more than the vertex
count, plus one.  Zero original costs are retained as positive unit costs. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def perturbCosts (source, output, length, vertices) {
  scale := vertices + 1
  for i in 0 .. length {
    mem[output + i] := scale * mem[source + i] + 1
  }
  return 0
}

def perturbCostsSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (costs, old, vertices) args => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, costs.length, vertices] ∧ old.length = costs.length ∧
      vertices + 1 < 2 ^ w ∧ ∀ c ∈ costs, HopPerturbation.cost vertices c < 2 ^ w⌝ *
      Assn.list source costs * Assn.list output old
  post := fun (costs, _, vertices) args value => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, costs.length, vertices] ∧ value = 0⌝ *
      Assn.list source costs * Assn.list output (costs.map (HopPerturbation.cost vertices))

theorem perturbCosts_meets {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some perturbCosts) :
    Meets w p f ((perturbCostsSpec w).withCost fun x _ => 80 * x.1.length + 50) := by
  sep_enter ⟨costs, old, vertices⟩
  have oldLength : old.length = costs.length := by assumption
  have bounded : ∀ c ∈ costs, HopPerturbation.cost vertices c < 2 ^ w := by assumption
  sep_step
  sep_for fun i => ⟨[source, output, costs.length, vertices, vertices + 1, i],
    i ≤ costs.length, 60 * (costs.length - i) + 10,
    [Assn.list source costs,
      Assn.list output ((costs.map (HopPerturbation.cost vertices)).take i ++ old.drop i)]⟩
  · have cellBound := bounded costs[i] (List.getElem_mem hhi)
    simp only [HopPerturbation.cost] at cellBound
    have bufferLength :
        ((costs.map (HopPerturbation.cost vertices)).take i ++ old.drop i).length = costs.length := by
      simp only [List.length_append, List.length_take, List.length_map, List.length_drop, oldLength]
      omega
    sep_run
    apply Std.set_take_append_drop (by simpa only [List.length_map] using hhi)
      (by simp only [List.length_map]; omega)
    simp only [List.getElem_map, HopPerturbation.cost]
  · sep_run
    rw [List.take_of_length_le (by simp only [List.length_map]; omega),
      List.drop_of_length_le (by omega), List.append_nil]

theorem perturbCosts_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some perturbCosts) :
    MeetsO w p f (perturbCostsSpec w) (fun x _ => x.1.length + 1) :=
  MeetsO.of_meets (perturbCosts_meets placed) (by wram_dominated)

theorem perturbCosts_noRand : perturbCosts.NoRand := by decide

def hopCostProgram : Program := ⟨[perturbCosts]⟩

theorem hopCostProgram_meets (w : ℕ) :
    Meets w hopCostProgram 0 ((perturbCostsSpec w).withCost fun x _ => 80 * x.1.length + 50) :=
  perturbCosts_meets (by rfl)

#print axioms perturbCosts_meets
#print axioms hopCostProgram_meets

end BuyAtBulkTight.WordRam
