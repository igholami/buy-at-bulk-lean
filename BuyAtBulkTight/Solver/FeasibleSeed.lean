import BuyAtBulk.Model.IntegralEmbedding
import Mathlib.Data.Finset.Max

/-! A finite, ordered feasibility scan for an explicit path inventory. It
constructs its own unit-path seed and reports infeasibility exactly. No
fractional solution or optimization certificate is supplied to the scan.
This does not assert that enumerating every graph path is efficient. -/
set_option autoImplicit false
namespace BuyAtBulkTight.Solver.FeasibleSeed
open BuyAtBulk
open scoped BigOperators

def allowedPaths (I : Instance) (i : Fin I.requestCount) : Finset (Fin I.pathCount) :=
  Finset.univ.filter (fun p => I.allowed i p = true)

def HasPaths (I : Instance) : Prop := ∀ i, (allowedPaths I i).Nonempty

instance hasPathsDecidable (I : Instance) : Decidable (HasPaths I) :=
  inferInstanceAs (Decidable (∀ i, (allowedPaths I i).Nonempty))

def initialRouting (I : Instance) (paths : HasPaths I) : I.IntegralRouting where
  path i := (allowedPaths I i).min' (paths i)
  allowed_path i := (Finset.mem_filter.mp (Finset.min'_mem _ (paths i))).2

def initialFractional (I : Instance) (paths : HasPaths I) : I.FractionalSolution :=
  I.toFractional (initialRouting I paths)

theorem initialFractional_feasible (I : Instance) (paths : HasPaths I) :
    I.Feasible (initialFractional I paths) := I.toFractional_feasible _

theorem hasPaths_iff_feasible (I : Instance) : HasPaths I ↔ ∃ f, I.Feasible f := by
  constructor
  · intro paths
    exact ⟨initialFractional I paths, initialFractional_feasible I paths⟩
  · rintro ⟨f, feasible⟩ i
    have total := feasible.2.2.2.1 i
    have nonzero : (∑ p, f.flow i p) ≠ 0 := by rw [total]; norm_num
    obtain ⟨p, _, mass⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_contra forbidden
    exact mass (feasible.2.2.1 i p (Bool.eq_false_iff.mpr forbidden))

def find (I : Instance) : Option I.FractionalSolution :=
  if paths : HasPaths I then some (initialFractional I paths) else none

theorem find_none_iff (I : Instance) : find I = none ↔ ¬∃ f, I.Feasible f := by
  rw [← hasPaths_iff_feasible]
  by_cases paths : HasPaths I <;> simp [find, paths]

theorem find_feasible (I : Instance) (f : I.FractionalSolution) (found : find I = some f) :
    I.Feasible f := by
  unfold find at found
  split_ifs at found with paths
  · cases Option.some.inj found
    exact initialFractional_feasible I paths

end BuyAtBulkTight.Solver.FeasibleSeed

#print axioms BuyAtBulkTight.Solver.FeasibleSeed.hasPaths_iff_feasible
