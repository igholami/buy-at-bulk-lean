import BuyAtBulkTight.Solver.SequentialPathFlows
import Mathlib.Combinatorics.SimpleGraph.Dart

set_option autoImplicit false

/-! Two parallel resource arcs and a sparse transit-arc inventory. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V)
local instance splitBasicDecEq : DecidableEq V := Classical.decEq _
local instance splitBasicDecRel : DecidableRel G.Adj := Classical.decRel _

abbrev SplitVertex (V : Type) := V × Bool
abbrev SplitArc := (V × Bool) ⊕ G.Dart

def splitTail : SplitArc G → SplitVertex V
  | .inl z => (z.1, false)
  | .inr d => (d.fst, true)

def splitHead : SplitArc G → SplitVertex V
  | .inl z => (z.1, true)
  | .inr d => (d.snd, false)

def splitCost (buying rental : V → ℤ) : SplitArc G → ℤ
  | .inl z => rental z.1 + if z.2 then buying z.1 else 0
  | .inr _ => 0

def openingUnits (M : ℕ) (x : V → ℝ) (v : V) : ℕ := ⌈(M : ℝ)*x v⌉₊

def splitCapacity (M : ℕ) (x : V → ℝ) : SplitArc G → ℤ
  | .inl z => if z.2 then 2*M else openingUnits M x z.1
  | .inr _ => 2*M

def splitDemand (M : ℕ) (s t : V) (w : SplitVertex V) : ℤ :=
  (if w=(s,false) then M else 0) - (if w=(t,true) then M else 0)

theorem openingUnits_cast {M : ℕ} (hM : 0 < M) (x : V → ℝ) (grid : ∀ v, OnGrid M (x v)) (v : V) :
    (openingUnits M x v : ℝ) = (M : ℝ)*x v := by
  have hmr : (0 : ℝ) < M := by exact_mod_cast hM
  have he := gridRound_eq hM (grid v)
  change (openingUnits M x v : ℝ)/(M : ℝ) = x v at he
  exact (div_eq_iff hmr.ne').mp he |>.trans (mul_comm _ _)

theorem dart_sum_eq {B : Type} [AddCommMonoid B] (g : V → V → B)
    (zero : ∀ u v, ¬G.Adj u v → g u v = 0) :
    (∑ d : G.Dart, g d.fst d.snd) = ∑ u, ∑ v, g u v := by
  have he := Fintype.sum_of_injective (fun d : G.Dart => d.toProd)
    SimpleGraph.Dart.toProd_injective (fun d : G.Dart => g d.fst d.snd)
    (fun z : V × V => g z.1 z.2) (by
      intro z hz
      apply zero z.1 z.2
      intro hadj
      exact hz ⟨⟨z,hadj⟩,rfl⟩) (fun _ => rfl)
  exact he.trans (Fintype.sum_prod_type _)

def extendDart {B : Type} [Zero B] (f : G.Dart → B) (u v : V) : B :=
  if hadj : G.Adj u v then f ⟨(u,v),hadj⟩ else 0

theorem extendDart_nonedge {B : Type} [Zero B] (f : G.Dart → B) (u v : V) (h : ¬G.Adj u v) :
    extendDart G f u v = 0 := by simp [extendDart,h]

@[simp] theorem extendDart_apply {B : Type} [Zero B] (f : G.Dart → B) (d : G.Dart) :
    extendDart G f d.fst d.snd = f d := by
  simp only [extendDart,d.adj,dif_pos]

theorem dart_incoming {B : Type} [AddCommMonoid B] (f : G.Dart → B) (v : V) :
    (∑ d : G.Dart, if d.snd=v then f d else 0) = ∑ u, extendDart G f u v := by
  have he := dart_sum_eq G (fun a b => if b=v then extendDart G f a b else 0) (by
    intro a b hab
    simp [extendDart_nonedge G f a b hab])
  simpa only [extendDart_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he

theorem dart_outgoing {B : Type} [AddCommMonoid B] (f : G.Dart → B) (v : V) :
    (∑ d : G.Dart, if d.fst=v then f d else 0) = ∑ u, extendDart G f v u := by
  have he := dart_sum_eq G (fun a b => if a=v then extendDart G f a b else 0) (by
    intro a b hab
    simp [extendDart_nonedge G f a b hab])
  rw [Finset.sum_comm] at he
  simpa only [extendDart_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he

end BuyAtBulkTight.Solver.Sequential
