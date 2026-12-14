import BuyAtBulkTight.Solver.SequentialExecution
import BuyAtBulkTight.Solver.SequentialApproximation
import BuyAtBulkTight.Solver.SequentialSplitNetwork

/-! Select from the stored candidates, with the paper's first-minimum tie rule.
The result includes the exact count of one-request interface invocations. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential

theorem argmin_map {A B : Type} (f : A → B) (cost : B → ℝ) (xs : List A) :
    (xs.map f).argmin cost = (xs.argmin (fun a => cost (f a))).map f := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    simp only [List.map_append, List.map_singleton, List.argmin_concat, ih]
    cases chosen : xs.argmin (fun a => cost (f a)) with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      split_ifs <;> rfl

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P) (c : Parameters) (oracle : S.ExcessOracle c.denominator)

/-- These valid initial flows are overwritten by the first complete sweep.
No optimization claim is assumed of them. -/
def initialFlows : ∀ i, UnitFlow (P i) :=
  fun i => UnitFlow.dirac (Classical.choice (inferInstance : Nonempty (P i)))

/-- The saved sweeps are evaluated once, then scanned in input order. -/
def recordedSelection (hh : 0 < h) (initial : ∀ i, UnitFlow (P i)) (T : ℕ) :
    S.FractionalRouting × ℕ :=
  let execution := S.recordedSweeps c oracle hh (GridOpening.initial c) initial T
  (((execution.candidates).argmin (fun f : S.FractionalRouting => f.cost)).getD (S.candidate hh initial),
    execution.calls)

theorem recordedSelection_output (hh : 0 < h) (initial : ∀ i, UnitFlow (P i))
    (T : ℕ) (hT : 0 < T) :
    (S.recordedSelection c oracle hh initial T).1 = S.bestCandidate c oracle hh T hT := by
  unfold recordedSelection
  change (((S.recordedSweeps c oracle hh (S.start c oracle 0) initial T).candidates).argmin
    (fun f : S.FractionalRouting => f.cost)).getD (S.candidate hh initial) = _
  rw [recordedSweeps_candidates]
  simp only [Nat.zero_add]
  rw [argmin_map, earliestMinimum_argmin _ T hT]
  rfl

theorem recordedSelection_calls (hh : 0 < h) (initial : ∀ i, UnitFlow (P i)) (T : ℕ) :
    (S.recordedSelection c oracle hh initial T).2 = h*T :=
  S.recordedSweeps_calls c oracle hh (GridOpening.initial c) initial T

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
