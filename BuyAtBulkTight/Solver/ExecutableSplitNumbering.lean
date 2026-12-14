import BuyAtBulkTight.Solver.ExecutableInstanceModel
import BuyAtBulkTight.Solver.SequentialSplitNetwork
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-!
# Explicit split-graph numbering and the one-output semantic bridge

Original vertices are already numbered by `Fin n`. Their split vertices
use `2*v` and `2*v+1`; their two resource arcs use those same first `2*n`
arc indices, followed by the given ordered directed original arcs. The
directed-arc equivalence describes the existing input order.

The resulting native instance is given the canonical proof-side model
from `ExecutableInstanceModel`. Its actual returned flow can therefore be
transported to the abstract split network through `canonicalIso`, without
executing a finite permutation or running another solver.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSplitNumbering

open Sequential ExecutableNetworkIsomorphism

def vertexNumber (n : ℕ) : SplitVertex (Fin n) ≃ Fin (2 * n) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))

@[simp] theorem vertexNumber_false (n : ℕ) (v : Fin n) :
    (vertexNumber n (v, false)).val = 2 * v.val := by
  simp [vertexNumber, finTwoEquiv, finProdFinEquiv]

@[simp] theorem vertexNumber_true (n : ℕ) (v : Fin n) :
    (vertexNumber n (v, true)).val = 2 * v.val + 1 := by
  simp [vertexNumber, finTwoEquiv, finProdFinEquiv, Nat.add_comm]

variable {n d : ℕ} (G : SimpleGraph (Fin n)) (dartOrder : G.Dart ≃ Fin d)

def arcNumber : SplitArc G ≃ Fin (2 * n + d) :=
  (Equiv.sumCongr (vertexNumber n) dartOrder).trans finSumFinEquiv

@[simp] theorem arcNumber_resource (v : Fin n) (side : Bool) :
    arcNumber G dartOrder (.inl (v, side)) = Fin.castAdd d (vertexNumber n (v, side)) := by
  simp only [arcNumber, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]

@[simp] theorem arcNumber_transit (dart : G.Dart) :
    arcNumber G dartOrder (.inr dart) = Fin.natAdd (2 * n) (dartOrder dart) := by
  simp only [arcNumber, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

def network (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :
    FiniteNetwork (Fin (2 * n)) (Fin (2 * n + d)) :=
  reindex (splitNetwork G M x buying rental s t) (vertexNumber n) (arcNumber G dartOrder)

def networkIso (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :
    Iso (splitNetwork G M x buying rental s t) (network G dartOrder M x buying rental s t) :=
  reindexIso _ _ _

def inputInstance (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :=
  ExecutableFinNetworkEncoding.toInstance (network G dartOrder M x buying rental s t)

theorem input_valid (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :
    (inputInstance G dartOrder M x buying rental s t).IsValid :=
  ExecutableFinNetworkEncoding.valid _

def canonicalModel (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :=
  ExecutableInstanceModel.model (inputInstance G dartOrder M x buying rental s t)
    (input_valid G dartOrder M x buying rental s t)

/-- This is the interpretation map used on the single actual machine
result, from the concrete ordered instance back to the abstract network. -/
def canonicalIso (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :
    Iso (splitNetwork G M x buying rental s t) (canonicalModel G dartOrder M x buying rental s t) :=
  (networkIso G dartOrder M x buying rental s t).trans
    (ExecutableInstanceModel.nativeIso (network G dartOrder M x buying rental s t))

theorem canonical_input (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :
    (canonicalModel G dartOrder M x buying rental s t).toInstance =
      inputInstance G dartOrder M x buying rental s t :=
  ExecutableInstanceModel.model_toInstance _ _

theorem input_vertexCount (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :
    (inputInstance G dartOrder M x buying rental s t).n = 2 * n := rfl

theorem input_arcCount (M : ℕ) (x : Fin n → ℝ) (buying rental : Fin n → ℤ) (s t : Fin n) :
    (inputInstance G dartOrder M x buying rental s t).m = 2 * n + d :=
  ExecutableFinNetworkEncoding.toInstance_m _

end BuyAtBulkTight.Solver.ExecutableSplitNumbering

#print axioms BuyAtBulkTight.Solver.ExecutableSplitNumbering.canonical_input
#print axioms BuyAtBulkTight.Solver.ExecutableSplitNumbering.canonicalIso
