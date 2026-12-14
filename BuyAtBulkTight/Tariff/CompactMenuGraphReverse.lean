import BuyAtBulkTight.Tariff.CompactMenuGraphForward
import BuyAtBulkTight.Tariff.CompactMenuCoefficients

/-! Reverse the node/option extension and connect every feasible compact
coordinate vector to an actual original-graph menu routing. Circulation
deletion is the only possible cost decrease. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphCompactMenu
open BuyAtBulk BuyAtBulk.NodeReduction
open MenuOptionExtension
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable (D : GraphData) {A : Fin D.resourceCount → Type} [∀ a, Fintype (A a)]
local instance : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

def reducedFractional (S : CompactMenu.PathSolution (data D) (Options D A)) :
    (reduced D).toInstance.FractionalSolution :=
  fromNodeFlow D (fun v => ∑ option, S.opening v option) S.flow

theorem reducedFractional_feasible (S : CompactMenu.PathSolution (data D) (Options D A)) :
    (reduced D).toInstance.Feasible (reducedFractional D S) := by
  apply fromNodeFlow_feasible
  · intro v
    exact ⟨Finset.sum_nonneg (fun option _ => S.opening_nonneg v option), S.opening_total v⟩
  · exact S.flow_nonneg
  · exact S.flow_unit
  · intro i v
    exact (S.throughput i v).symm.trans_le
      (Finset.sum_le_sum (fun option _ => S.capacity i v option))

def originalFractional (S : CompactMenu.PathSolution (data D) (Options D A)) :
    D.toInstance.FractionalSolution :=
  transportFractional (reduced D).toInstance _ D.toInstance.allowed D.toInstance.uses
    (projectCode D) (reducedFractional D S)

theorem originalFractional_feasible (S : CompactMenu.PathSolution (data D) (Options D A)) :
    D.toInstance.Feasible (originalFractional D S) :=
  transport_feasible (reduced D).toInstance _ D.toInstance.allowed D.toInstance.uses
    (projectCode D) (projectCode_allowed D) (projectCode_uses D) _ (reducedFractional_feasible D S)

theorem originalFractional_throughput (S : CompactMenu.PathSolution (data D) (Options D A))
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    D.toInstance.resourceFlow (originalFractional D S) i a =
      ∑ option, S.usage i (resourceVertex D a) option := by
  calc
    _ = (reduced D).toInstance.resourceFlow (reducedFractional D S) i a :=
      transport_resourceFlow (reduced D).toInstance _ D.toInstance.allowed D.toInstance.uses
        (projectCode D) (projectCode_uses D) _ i a
    _ = ∑ p, if resourceVertex D a ∈ p.val.support then S.flow i p else 0 :=
      fromNodeFlow_resourceFlow D _ S.flow i a
    _ = _ := (S.throughput i (resourceVertex D a)).symm

def toGlobal (default : (a : Fin D.resourceCount) → A a)
    (S : CompactMenu.PathSolution (data D) (Options D A)) :
    GlobalMenuSolution D.toInstance A where
  opening := collapseValue (resourceVertex D) default S.opening
  usage i := collapseValue (resourceVertex D) default (S.usage i)
  flow := (originalFractional D S).flow
  opening_nonneg := collapse_nonneg _ _ _ S.opening_nonneg
  opening_total a := by
    rw [collapse_total]
    exact S.opening_total (resourceVertex D a)
  usage_nonneg i := collapse_nonneg _ _ _ (S.usage_nonneg i)
  capacity i := collapse_mono _ _ _ _ (S.capacity i)
  flow_nonneg := (originalFractional_feasible D S).2.1
  flow_forbidden := (originalFractional_feasible D S).2.2.1
  flow_unit := (originalFractional_feasible D S).2.2.2.1
  throughput i a := by
    rw [collapse_total]
    exact (originalFractional_throughput D S i a).symm

theorem toGlobal_cost (default : (a : Fin D.resourceCount) → A a)
    (S : CompactMenu.PathSolution (data D) (Options D A))
    (buying rental : (a : Fin D.resourceCount) → A a → ℚ) :
    (toGlobal D default S).cost buying rental =
      S.cost (nodePrice D default buying) (nodePrice D default rental) := by
  unfold GlobalMenuSolution.cost CompactMenu.PathSolution.cost
  rw [affine_payment_separation, affine_payment_separation]
  apply congrArg₂ (· + ·)
  · exact collapse_cost (resourceVertex D) default buying S.opening
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg (D.demand i * ·)
    exact collapse_cost (resourceVertex D) default rental (S.usage i)

def compactToGlobal (default : (a : Fin D.resourceCount) → A a)
    (S : CompactMenu.Solution (data D) (Options D A)) : GlobalMenuSolution D.toInstance A :=
  toGlobal D default S.toPath

theorem compactToGlobal_cost_le (default : (a : Fin D.resourceCount) → A a)
    (S : CompactMenu.Solution (data D) (Options D A))
    (buying rental : (a : Fin D.resourceCount) → A a → ℚ)
    (rental_nonneg : ∀ a option, 0 ≤ rental a option) :
    (compactToGlobal D default S).cost buying rental ≤
      S.cost (nodePrice D default buying) (nodePrice D default rental) := by
  rw [compactToGlobal, toGlobal_cost]
  exact S.toPath_cost_le _ _ (price_nonneg _ _ _ rental_nonneg)

/-- The objective minimum of the compact matrix induces an actual minimum
of the complete original-graph menu LP. The optimizer's output, rather than
an independently chosen path optimum, is what this theorem projects. -/
theorem optimal_coordinates_global (default : (a : Fin D.resourceCount) → A a)
    (buying rental : (a : Fin D.resourceCount) → A a → ℚ)
    (rental_nonneg : ∀ a option, 0 ≤ rental a option)
    (x : CompactMenu.Coordinate D.requestCount (Options D A))
    (feasible : (CompactMenu.linearProblem (data D) (Options D A)
      (nodePrice D default buying) (nodePrice D default rental)).Feasible x)
    (minimum : ∀ y, (CompactMenu.linearProblem (data D) (Options D A)
      (nodePrice D default buying) (nodePrice D default rental)).Feasible y →
      (CompactMenu.linearProblem (data D) (Options D A)
        (nodePrice D default buying) (nodePrice D default rental)).objective x ≤
      (CompactMenu.linearProblem (data D) (Options D A)
        (nodePrice D default buying) (nodePrice D default rental)).objective y) :
    let best := compactToGlobal D default (CompactMenu.ofCoordinates (data D)
      (nodePrice D default buying) (nodePrice D default rental) x feasible)
    ∀ other : GlobalMenuSolution D.toInstance A,
      best.cost buying rental ≤ other.cost buying rental := by
  intro best other
  calc
    best.cost buying rental ≤ _ := compactToGlobal_cost_le D default _ buying rental rental_nonneg
    _ = _ := CompactMenu.ofCoordinates_cost (data D) _ _ x feasible
    _ ≤ _ := minimum (compactFromGlobal D other).coordinates
      ((compactFromGlobal D other).coordinates_feasible _ _)
    _ = _ := (compactFromGlobal D other).objective_coordinates _ _
    _ = other.cost buying rental := compactFromGlobal_cost D other default buying rental

/-- Nonempty compact optimization, followed by the proved projection,
attains the minimum over every original-graph path/menu solution. -/
theorem compact_global_minimum (default : (a : Fin D.resourceCount) → A a)
    (buying rental : (a : Fin D.resourceCount) → A a → ℚ)
    (rental_nonneg : ∀ a option, 0 ≤ rental a option)
    (seed : GlobalMenuSolution D.toInstance A) :
    ∃ best : GlobalMenuSolution D.toInstance A, ∀ other : GlobalMenuSolution D.toInstance A,
      best.cost buying rental ≤ other.cost buying rental := by
  obtain ⟨best, minimum⟩ := CompactMenu.compact_minimum_attained (data D)
    (nodePrice D default buying) (nodePrice D default rental) (compactFromGlobal D seed)
  refine ⟨compactToGlobal D default best, ?_⟩
  intro other
  calc
    _ ≤ _ := compactToGlobal_cost_le D default best buying rental rental_nonneg
    _ ≤ _ := minimum (compactFromGlobal D other)
    _ = _ := compactFromGlobal_cost D other default buying rental

theorem compact_minimum_from_fractional (default : (a : Fin D.resourceCount) → A a)
    (buying rental : (a : Fin D.resourceCount) → A a → ℚ)
    (rental_nonneg : ∀ a option, 0 ≤ rental a option)
    (seed : D.toInstance.FractionalSolution) (feasible : D.toInstance.Feasible seed) :
    ∃ best : GlobalMenuSolution D.toInstance A, ∀ other : GlobalMenuSolution D.toInstance A,
      best.cost buying rental ≤ other.cost buying rental :=
  compact_global_minimum D default buying rental rental_nonneg
    (GlobalMenuSolution.ofFractional D.toInstance A seed feasible default)

theorem compact_variable_count :
    Fintype.card (CompactMenu.VariableIndex D.requestCount (Options D A)) =
      Fintype.card (NodeReduction.Vertex D) * (1 + ∑ a, Fintype.card (A a)) +
      D.requestCount * (Fintype.card (NodeReduction.Vertex D) * (1 + ∑ a, Fintype.card (A a)) +
        Fintype.card (NodeReduction.Vertex D) + Fintype.card (NodeReduction.Vertex D)^2) := by
  rw [CompactMenu.variable_count]
  simp [Options, sharedOption_count]

theorem compact_constraint_count :
    Fintype.card (CompactMenu.ConstraintIndex D.requestCount (Options D A)) =
      2*Fintype.card (NodeReduction.Vertex D)*(1 + ∑ a, Fintype.card (A a)) +
      3*D.requestCount*Fintype.card (NodeReduction.Vertex D)*(1 + ∑ a, Fintype.card (A a)) +
      8*D.requestCount*Fintype.card (NodeReduction.Vertex D) +
      3*D.requestCount*Fintype.card (NodeReduction.Vertex D)^2 + Fintype.card (NodeReduction.Vertex D) := by
  rw [CompactMenu.constraint_count]
  simp [Options, sharedOption_count]
  ring

end BuyAtBulkTight.Tariff.GraphCompactMenu

#print axioms BuyAtBulkTight.Tariff.GraphCompactMenu.compactToGlobal_cost_le
#print axioms BuyAtBulkTight.Tariff.GraphCompactMenu.optimal_coordinates_global
#print axioms BuyAtBulkTight.Tariff.GraphCompactMenu.compact_variable_count
#print axioms BuyAtBulkTight.Tariff.GraphCompactMenu.compact_minimum_from_fractional
