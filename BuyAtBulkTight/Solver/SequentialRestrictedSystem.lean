import BuyAtBulkTight.Solver.SequentialRestrictedGraph
import BuyAtBulkTight.Solver.SequentialRestriction
import BuyAtBulkTight.Solver.SequentialReindex
import BuyAtBulkTight.Solver.SequentialScaledGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
The bounded-resource path subtype is the complete path system of an actual
commodity-dependent vertex-deleted graph. This identifies the restricted,
rounded resource model with a reindexing of the actual graph excess-flow
oracle. Neither a primal-dual identity nor an optimization oracle is assumed.
-/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
variable {V : Type} [Fintype V] {h : ℕ}
local instance restrictedSystemDecEq : DecidableEq V := Classical.decEq _
local instance restrictedSystemDecRel (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _
attribute [local instance] Classical.propDecidable

namespace RestrictedNodeSystem
variable (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℝ) (rental : Fin h → V → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v) (B : ℝ)

abbrev original := nodeResourceSystem graphs source target buying rental hb hc

def good (i : Fin h) (v : V) : Prop := buying v ≤ B ∧ rental i v ≤ B

def retainedGraphs (i : Fin h) : SimpleGraph V :=
  keepGraph (graphs i) (good buying rental B i)

def toGoodPath (i : Fin h) :
    (original graphs source target buying rental hb hc).RestrictedPath B i ≃
      GoodPath (graphs i) (good buying rental B i) (source i) (target i) :=
  Equiv.subtypeEquivRight fun p => by
    simp only [ResourceSystem.Admissible, original, nodeResourceSystem,
      List.mem_toFinset, good]

@[simp] theorem toGoodPath_val (i : Fin h)
    (p : (original graphs source target buying rental hb hc).RestrictedPath B i) :
    (toGoodPath graphs source target buying rental hb hc B i p).val = p.val := rfl

variable [paths : ∀ i, Nonempty
  ((original graphs source target buying rental hb hc).RestrictedPath B i)]
include paths

theorem source_good (i : Fin h) : good buying rental B i (source i) := by
  let p := Classical.choice (inferInstance :
    Nonempty ((original graphs source target buying rental hb hc).RestrictedPath B i))
  exact goodPath_source (graphs i) (good buying rental B i)
    (toGoodPath graphs source target buying rental hb hc B i p)

/-- Every restricted path is transferred to the retained graph, and every
retained-graph path returns to that exact subtype. -/
def pathEquiv (i : Fin h) :
    (original graphs source target buying rental hb hc).RestrictedPath B i ≃
      (retainedGraphs graphs buying rental B i).Path (source i) (target i) :=
  (toGoodPath graphs source target buying rental hb hc B i).trans
    (keepPathEquiv (graphs i) (good buying rental B i)
      (source_good graphs source target buying rental hb hc B i))

@[simp] theorem pathEquiv_support (i : Fin h)
    (p : (original graphs source target buying rental hb hc).RestrictedPath B i) :
    (pathEquiv graphs source target buying rental hb hc B i p).val.support =
      p.val.val.support := by
  exact keepPathEquiv_support (graphs i) (good buying rental B i)
    (source_good graphs source target buying rental hb hc B i)
    (toGoodPath graphs source target buying rental hb hc B i p)

theorem retained_path_nonempty (i : Fin h) :
    Nonempty ((retainedGraphs graphs buying rental B i).Path (source i) (target i)) :=
  ⟨pathEquiv graphs source target buying rental hb hc B i (Classical.choice inferInstance)⟩

/-- Apply exactly the same coefficient masks as the abstract restriction. -/
def retainedSystem :=
  nodeResourceSystem (retainedGraphs graphs buying rental B) source target
    ((original graphs source target buying rental hb hc).restrictedSystem B).buying
    ((original graphs source target buying rental hb hc).restrictedSystem B).rental
    ((original graphs source target buying rental hb hc).restrictedSystem B).buying_nonneg
    ((original graphs source target buying rental hb hc).restrictedSystem B).rental_nonneg

theorem restricted_eq_reindex :
    (original graphs source target buying rental hb hc).restrictedSystem B =
      (retainedSystem graphs source target buying rental hb hc B).reindex
        (pathEquiv graphs source target buying rental hb hc B) := by
  unfold ResourceSystem.restrictedSystem ResourceSystem.reindex retainedSystem
    original nodeResourceSystem
  congr 1
  funext i p
  exact congrArg List.toFinset
    (pathEquiv_support graphs source target buying rental hb hc B i p).symm

theorem rounded_restricted_eq_reindex (Q : ℕ) (L : ℝ) :
    ((original graphs source target buying rental hb hc).restrictedSystem B).rounded Q L =
      ((retainedSystem graphs source target buying rental hb hc B).rounded Q L).reindex
        (pathEquiv graphs source target buying rental hb hc B) := by
  rw [restricted_eq_reindex graphs source target buying rental hb hc B]
  rfl

/-- The actual rounded graph oracle, transported through the proved exact
path equivalence. The only nonemptiness premise is derived by the checked
optimum-restriction theorem when this is used in preprocessing. -/
def roundedOracle (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle
      (((original graphs source target buying rental hb hc).restrictedSystem B).rounded Q L) M := by
  letI : ∀ i, Nonempty
      ((retainedGraphs graphs buying rental B i).Path (source i) (target i)) :=
    retained_path_nonempty graphs source target buying rental hb hc B
  rw [rounded_restricted_eq_reindex graphs source target buying rental hb hc B Q L]
  apply ResourceSystem.reindexOracle
  exact roundedGraphOracle (retainedGraphs graphs buying rental B) source target
    ((original graphs source target buying rental hb hc).restrictedSystem B).buying
    ((original graphs source target buying rental hb hc).restrictedSystem B).rental
    ((original graphs source target buying rental hb hc).restrictedSystem B).buying_nonneg
    ((original graphs source target buying rental hb hc).restrictedSystem B).rental_nonneg
    Q L M hM

end RestrictedNodeSystem

#print axioms RestrictedNodeSystem.restricted_eq_reindex
#print axioms RestrictedNodeSystem.roundedOracle

end BuyAtBulkTight.Solver.Sequential
