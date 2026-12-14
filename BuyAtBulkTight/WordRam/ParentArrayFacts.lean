import BuyAtBulkTight.WordRam.ParentTrace
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-! Exact array semantics for reading a parent chain with vertex-count fuel.
After the root is reached the fixed-length output is padded with the root;
the separately returned length identifies precisely the actual simple path. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

theorem ParentChain.length_pos {parent : ℕ → ℕ} {source target : ℕ} {path : List ℕ}
    (chain : ParentChain parent source target path) : 0 < path.length := by
  cases path with
  | nil => exact (chain.nonempty rfl).elim
  | cons _ _ => simp

theorem ParentChain.getD_zero {parent : ℕ → ℕ} {source target : ℕ} {path : List ℕ}
    (chain : ParentChain parent source target path) : path.getD 0 source = target := by
  cases chain <;> rfl

theorem ParentChain.getD_root_iff {parent : ℕ → ℕ} {source target : ℕ} {path : List ℕ}
    (chain : ParentChain parent source target path) (i : ℕ) :
    path.getD i source = source ↔ path.length ≤ i + 1 := by
  induction chain generalizing i with
  | root => cases i <;> simp
  | @step target tail different chain ih =>
    cases i with
    | zero =>
      have positive := chain.length_pos
      simp only [List.getD_cons_zero, List.length_cons]
      omega
    | succ i =>
      rw [List.getD_cons_succ, ih]
      simp only [List.length_cons]
      omega

theorem ParentChain.getD_next {parent : ℕ → ℕ} {source target : ℕ} {path : List ℕ}
    (chain : ParentChain parent source target path) (i : ℕ)
    (different : path.getD i source ≠ source) :
    parent (path.getD i source) = path.getD (i + 1) source := by
  induction chain generalizing i with
  | root => cases i <;> simp at different
  | @step target tail notRoot chain ih =>
    cases i with
    | zero => simpa only [List.getD_cons_zero, List.getD_cons_succ] using chain.getD_zero.symm
    | succ i =>
      simp only [List.getD_cons_succ] at different ⊢
      exact ih i different

theorem ParentChain.getD_mem {parent : ℕ → ℕ} {source target : ℕ} {path : List ℕ}
    (chain : ParentChain parent source target path) (i : ℕ) : path.getD i source ∈ path := by
  by_cases inside : i < path.length
  · rw [List.getD_eq_getElem _ _ inside]
    exact List.getElem_mem inside
  · have root : path.getD i source = source := (chain.getD_root_iff i).mpr (by omega)
    rw [root]
    exact chain.source_mem

theorem ParentChain.getD_next_root {parent : ℕ → ℕ} {source target : ℕ} {path : List ℕ}
    (chain : ParentChain parent source target path) (i : ℕ)
    (root : path.getD i source = source) : path.getD (i + 1) source = source :=
  (chain.getD_root_iff (i + 1)).mpr (by have := (chain.getD_root_iff i).mp root; omega)

def parentTraceArray (vertices source : ℕ) (path : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin vertices => path.getD i.val source

@[simp] theorem parentTraceArray_length (vertices source : ℕ) (path : List ℕ) :
    (parentTraceArray vertices source path).length = vertices := by
  simp only [parentTraceArray, List.length_ofFn]

theorem parentTraceArray_prefix (vertices source : ℕ) (path : List ℕ)
    (bounded : path.length ≤ vertices) :
    (parentTraceArray vertices source path).take path.length = path := by
  apply List.ext_getElem
  · simp only [List.length_take, parentTraceArray_length]
    omega
  · intro i left right
    simp only [List.getElem_take, parentTraceArray, List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ right

theorem parentTraceArray_eq_append (vertices source : ℕ) (path : List ℕ)
    (bounded : path.length ≤ vertices) :
    parentTraceArray vertices source path =
      path ++ (parentTraceArray vertices source path).drop path.length := by
  conv_lhs => rw [← List.take_append_drop path.length (parentTraceArray vertices source path)]
  rw [parentTraceArray_prefix vertices source path bounded]

theorem ParentChain.counter_step {parent : ℕ → ℕ} {source target : ℕ} {path : List ℕ}
    (chain : ParentChain parent source target path) (i : ℕ) :
    min (i + 1) (path.length - 1) =
      if path.getD i source = source then min i (path.length - 1)
      else min i (path.length - 1) + 1 := by
  by_cases root : path.getD i source = source
  · simp only [root, ite_true]
    have := (chain.getD_root_iff i).mp root
    omega
  · simp only [root, ite_false]
    have := (chain.getD_root_iff i).not.mp root
    omega

#print axioms ParentChain.getD_next
#print axioms parentTraceArray_prefix

end BuyAtBulkTight.WordRam
