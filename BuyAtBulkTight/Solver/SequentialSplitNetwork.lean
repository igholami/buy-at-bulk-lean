import BuyAtBulkTight.Solver.SequentialSplitCosts
import BuyAtBulkTight.Solver.NetworkEncoding

set_option autoImplicit false

/-! A genuine integer-capacitated min-cost-flow instance for one request. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance splitNetworkDecEq : DecidableEq V := Classical.decEq _
local instance splitNetworkDecRel : DecidableRel G.Adj := Classical.decRel _

def splitNetwork (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ) (s t : V) :
    FiniteNetwork (SplitVertex V) (SplitArc G) where
  tail := splitTail G
  head := splitHead G
  lower := fun _ => 0
  upper := splitCapacity G M x
  cost := splitCost G buying rental
  demand := splitDemand M s t

@[simp] theorem splitNetwork_balance (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ)
    (flow : SplitArc G → ℝ) (w : SplitVertex V) :
    (splitNetwork G M x buying rental s t).balance flow w = splitBalance G flow w := by
  classical
  unfold FiniteNetwork.balance splitBalance
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : w=splitTail G e <;> by_cases hh : w=splitHead G e <;>
    simp [splitNetwork,ht,hh]

@[simp] theorem splitNetwork_objective (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ)
    (flow : SplitArc G → ℝ) :
    (splitNetwork G M x buying rental s t).objective flow = splitObjective G buying rental flow := rfl

theorem liftedFlow_feasible {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (f : UnitFlow (G.Path s t)) :
    (splitNetwork G M x buying rental s t).Feasible (liftedFlow G M x f) := by
  refine ⟨?_,?_⟩
  · intro w
    rw [splitNetwork_balance]
    exact liftedFlow_balance G M x f w
  · intro e
    simpa only [splitNetwork,Int.cast_zero] using liftedFlow_bounds G hM x hx grid f e

def UnitFlow.dirac {A : Type} [Fintype A] (a : A) : UnitFlow A := by
  classical
  exact {
    mass := fun b => if b=a then 1 else 0
    nonneg := fun b => by split_ifs <;> norm_num
    unit := by simp }

theorem splitNetwork_integral_optimum {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) :
    ∃ g : SplitArc G → ℤ, (splitNetwork G M x buying rental s t).Optimal (fun e => (g e : ℝ)) :=
  (splitNetwork G M x buying rental s t).exists_integral_optimum
    ⟨liftedFlow G M x (UnitFlow.dirac path), liftedFlow_feasible G hM x hx grid buying rental _⟩

def projectedNode (M : ℕ) (g : SplitArc G → ℤ) (v : V) : ℚ :=
  ((g (.inl (v,false)) : ℚ)+(g (.inl (v,true)) : ℚ))/M

def projectedTransport (M : ℕ) (g : SplitArc G → ℤ) (u v : V) : ℚ :=
  extendDart G (fun d => (g (.inr d) : ℚ)/(M : ℚ)) u v

theorem extendDart_div (g : G.Dart → ℚ) (m : ℚ) (u v : V) :
    extendDart G (fun d => g d/m) u v = extendDart G g u v/m := by
  by_cases h : G.Adj u v <;> simp [extendDart,h]

theorem projectedTransport_nonneg {M : ℕ} (x : V → ℝ) (buying rental : V → ℤ)
    (g : SplitArc G → ℤ) (feasible : (splitNetwork G M x buying rental s t).Feasible (fun e => (g e : ℝ)))
    (u v : V) : 0 ≤ projectedTransport G M g u v := by
  unfold projectedTransport extendDart
  split_ifs with hadj
  · apply div_nonneg _ (Nat.cast_nonneg M)
    have h : (0 : ℝ) ≤ (g (.inr ⟨(u,v),hadj⟩) : ℝ) := by
      simpa only [splitNetwork,Int.cast_zero] using (feasible.2 (.inr ⟨(u,v),hadj⟩)).1
    exact_mod_cast h
  · rfl

end BuyAtBulkTight.Solver.Sequential
