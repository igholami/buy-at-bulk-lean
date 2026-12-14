import BuyAtBulkTight.Solver.SequentialRun
import Mathlib.Data.List.MinMax

/-! Algorithm 4 keeps the earlier candidate in a tie.  The ordered list fold
below implements that selection rule; it does not choose an unspecified
minimizer.  Costs are real-valued here, so an executable rational refinement
and its arithmetic cost remain separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential

def earliestMinimum (cost : ℕ → ℝ) (T : ℕ) : ℕ :=
  ((List.range T).argmin cost).getD 0

theorem earliestMinimum_argmin (cost : ℕ → ℝ) (T : ℕ) (hT : 0 < T) :
    (List.range T).argmin cost = some (earliestMinimum cost T) := by
  unfold earliestMinimum
  cases answer : (List.range T).argmin cost with
  | none =>
    have empty := List.argmin_eq_none.mp answer
    have zero : T = 0 := by simpa using empty
    omega
  | some i => rfl

theorem earliestMinimum_lt (cost : ℕ → ℝ) (T : ℕ) (hT : 0 < T) :
    earliestMinimum cost T < T :=
  List.mem_range.mp (List.argmin_mem (earliestMinimum_argmin cost T hT))

theorem earliestMinimum_le_cost (cost : ℕ → ℝ) (T : ℕ) (hT : 0 < T)
    (t : ℕ) (ht : t < T) : cost (earliestMinimum cost T) ≤ cost t :=
  List.le_of_mem_argmin (List.mem_range.mpr ht) (earliestMinimum_argmin cost T hT)

theorem range_index_eq (T t : ℕ) (ht : t < T) : (List.range T).idxOf t = t := by
  have equality := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_range.mpr ht))
  simpa only [List.getElem_range] using equality

theorem earliestMinimum_first (cost : ℕ → ℝ) (T : ℕ) (hT : 0 < T)
    (t : ℕ) (ht : t < T) (tie : cost t ≤ cost (earliestMinimum cost T)) :
    earliestMinimum cost T ≤ t := by
  have earlier := List.index_of_argmin (earliestMinimum_argmin cost T hT)
    (List.mem_range.mpr ht) tie
  simpa only [range_index_eq T _ (earliestMinimum_lt cost T hT), range_index_eq T t ht]
    using earlier

end BuyAtBulkTight.Solver.Sequential
