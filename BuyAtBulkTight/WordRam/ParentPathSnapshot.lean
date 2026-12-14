import BuyAtBulkTight.WordRam.NativeParentPath

/-! Instantiate the native reader from the parent pointers already in memory.
The snapshot is a mathematical description of those cells; the machine reads
them directly, and its only writes are to the designated output buffer. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM

def parentPathSnapshot (memory : ℕ → ℕ) (pp source target vertices output : ℕ) (path : List ℕ) :
    ParentPathInput where
  parents := List.ofFn fun v : Fin vertices => memory (pp + v.val)
  old := List.ofFn fun v : Fin vertices => memory (output + v.val)
  source := source
  target := target
  path := path
  parentBase := pp
  output := output

theorem parentPathSnapshot_args (memory : ℕ → ℕ) (pp source target vertices output : ℕ) (path : List ℕ) :
    (parentPathSnapshot memory pp source target vertices output path).args =
      [pp, source, target, vertices, output] := by
  simp only [parentPathSnapshot, ParentPathInput.args, List.length_ofFn]

theorem parentPathSnapshot_pre {memory : ℕ → ℕ} {w pp source target vertices output : ℕ}
    {path : List ℕ} (chain : ParentChain (fun v => memory (pp + v)) source target path)
    (length : path.length ≤ vertices) (bounded : ∀ v ∈ path, v < vertices)
    (separated : pp + vertices ≤ output) (space : output + vertices ≤ 2 ^ w)
    (memoryWords : ∀ a, memory a < 2 ^ w) :
    (nativeParentPathC w (parentPathSnapshot memory pp source target vertices output path)).pre
      [pp, source, target, vertices, output] memory := by
  let input := parentPathSnapshot memory pp source target vertices output path
  have parentLength : input.parents.length = vertices := by simp only [input, parentPathSnapshot, List.length_ofFn]
  have oldLength : input.old.length = vertices := by simp only [input, parentPathSnapshot, List.length_ofFn]
  have parentAt : ListAt memory pp input.parents := by
    intro i bound
    simp only [input, parentPathSnapshot, List.getElem_ofFn]
  have oldAt : ListAt memory output input.old := by
    intro i bound
    simp only [input, parentPathSnapshot, List.getElem_ofFn]
  have values : ∀ v ∈ path, input.parents.getD v 0 = memory (pp + v) := by
    intro v member
    rw [List.getD_eq_getElem _ _ (by rw [parentLength]; exact bounded v member)]
    simp only [input, parentPathSnapshot, List.getElem_ofFn]
  have inputChain : ParentChain (fun v => input.parents.getD v 0) source target path :=
    chain.congr (fun v member _ => values v member)
  refine ⟨(parentPathSnapshot_args memory pp source target vertices output path).symm,
    parentAt, oldAt, ?_, inputChain, ?_, ?_, ?_, ?_, ?_, memoryWords⟩
  · rw [oldLength, parentLength]
  · rwa [parentLength]
  · change ∀ v ∈ path, v < input.parents.length
    simpa only [parentLength] using bounded
  · apply NativeArrays.intervals_disjoint
    left
    change pp + input.parents.length ≤ output
    simpa only [parentLength] using separated
  · change pp + input.parents.length ≤ 2 ^ w
    rw [parentLength]
    omega
  · change output + input.old.length ≤ 2 ^ w
    rwa [oldLength]

#print axioms parentPathSnapshot_pre

end BuyAtBulkTight.WordRam
