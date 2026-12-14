import Mathlib.Data.List.Range
import Mathlib.Data.List.Nodup

/-! A computable parent-table trace and its exact finite termination bound.
Strictly decreasing labels rule out repeated vertices, even when the original
unperturbed arc costs are zero. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

inductive ParentChain (parent : ℕ → ℕ) (source : ℕ) : ℕ → List ℕ → Prop
  | root : ParentChain parent source source [source]
  | step {v : ℕ} {tail : List ℕ} : v ≠ source → ParentChain parent source (parent v) tail →
      ParentChain parent source v (v :: tail)

def traceParentsFuel (fuel source : ℕ) (parent : ℕ → ℕ) (v : ℕ) : Option (List ℕ) :=
  match fuel with
  | 0 => none
  | rest + 1 => if v = source then some [v] else
      (traceParentsFuel rest source parent (parent v)).map (v :: ·)

theorem ParentChain.nonempty {parent : ℕ → ℕ} {source v : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path) : path ≠ [] := by cases chain <;> simp

theorem ParentChain.head {parent : ℕ → ℕ} {source v : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path) : path.head? = some v := by cases chain <;> rfl

theorem ParentChain.source_mem {parent : ℕ → ℕ} {source v : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path) : source ∈ path := by
  induction chain with
  | root => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem ParentChain.congr {parent other : ℕ → ℕ} {source v : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path)
    (agree : ∀ u ∈ path, u ≠ source → other u = parent u) :
    ParentChain other source v path := by
  induction chain with
  | root => exact ParentChain.root
  | @step v tail different chain ih =>
    apply ParentChain.step different
    rw [agree v (by simp) different]
    exact ih (fun u member => agree u (List.mem_cons_of_mem _ member))

theorem ParentChain.trace {parent : ℕ → ℕ} {source v fuel : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path) (enough : path.length ≤ fuel) :
    traceParentsFuel fuel source parent v = some path := by
  induction chain generalizing fuel with
  | root =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => simp [traceParentsFuel]
  | @step v tail different chain ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have smaller : tail.length ≤ fuel := by simpa using enough
      simp only [traceParentsFuel, different, ite_false, ih smaller, Option.map_some]

theorem traceParentsFuel_sound {fuel source v : ℕ} {parent : ℕ → ℕ} {path : List ℕ}
    (result : traceParentsFuel fuel source parent v = some path) :
    ParentChain parent source v path ∧ path.length ≤ fuel := by
  induction fuel generalizing v path with
  | zero => simp [traceParentsFuel] at result
  | succ fuel ih =>
    simp only [traceParentsFuel] at result
    by_cases same : v = source
    · simp only [same, ite_true, Option.some.injEq] at result
      subst path
      exact ⟨same ▸ ParentChain.root, by simp⟩
    · simp only [same, ite_false] at result
      cases recursive : traceParentsFuel fuel source parent (parent v) with
      | none => simp [recursive] at result
      | some tail =>
        simp only [recursive, Option.map_some, Option.some.injEq] at result
        subst path
        obtain ⟨chain, length⟩ := ih recursive
        exact ⟨ParentChain.step same chain, by simp only [List.length_cons]; omega⟩

section Decreasing
variable {parent distance : ℕ → ℕ} {source : ℕ} {reachable : ℕ → Prop}
  (closed : ∀ v, reachable v → v ≠ source → reachable (parent v))
  (decreasing : ∀ v, reachable v → v ≠ source → distance (parent v) < distance v)

include closed decreasing

theorem parentChain_exists {v : ℕ} (valid : reachable v) :
    ∃ path, ParentChain parent source v path := by
  have all : ∀ k v, distance v = k → reachable v → ∃ path, ParentChain parent source v path := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v value valid
      by_cases same : v = source
      · exact ⟨[v], same ▸ ParentChain.root⟩
      · have smaller : distance (parent v) < k := by rw [← value]; exact decreasing v valid same
        obtain ⟨tail, chain⟩ := ih _ smaller (parent v) rfl (closed v valid same)
        exact ⟨v :: tail, ParentChain.step same chain⟩
  exact all _ v rfl valid

omit decreasing in
theorem ParentChain.all_reachable {v : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path) (valid : reachable v) :
    ∀ u ∈ path, reachable u := by
  induction chain with
  | root => simpa using valid
  | @step v tail different chain ih =>
    intro u member
    rcases List.mem_cons.mp member with rfl | member
    · exact valid
    · exact ih (closed v valid different) u member

theorem ParentChain.distance_le {v : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path) (valid : reachable v) :
    ∀ u ∈ path, distance u ≤ distance v := by
  induction chain with
  | root =>
    intro u member
    rcases List.mem_singleton.mp member with rfl
    exact le_rfl
  | @step v tail different chain ih =>
    intro u member
    rcases List.mem_cons.mp member with rfl | member
    · exact le_rfl
    · exact (ih (closed v valid different) u member).trans (decreasing v valid different).le

theorem ParentChain.nodup {v : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path) (valid : reachable v) : path.Nodup := by
  induction chain with
  | root => simp
  | @step v tail different chain ih =>
    have validParent := closed v valid different
    refine List.nodup_cons.mpr ⟨?_, ih validParent⟩
    intro member
    have back := chain.distance_le closed decreasing validParent v member
    exact (Nat.not_lt_of_ge back) (decreasing v valid different)

theorem ParentChain.length_le {vertices v : ℕ} {path : List ℕ}
    (bounded : ∀ u, reachable u → u < vertices)
    (chain : ParentChain parent source v path) (valid : reachable v) : path.length ≤ vertices := by
  have subset : path ⊆ List.range vertices := by
    intro u member
    exact List.mem_range.mpr (bounded u (chain.all_reachable closed valid u member))
  simpa using (chain.nodup closed decreasing valid).length_le_of_subset subset

/-- A vertex-count fuel bound is proved from the actual strict label descent;
it is not an assumed runtime counter or an assumed simple path. -/
theorem traceParentsFuel_complete (vertices v : ℕ)
    (bounded : ∀ u, reachable u → u < vertices) (valid : reachable v) :
    ∃ path, traceParentsFuel vertices source parent v = some path ∧
      ParentChain parent source v path ∧ path.Nodup ∧ path.length ≤ vertices ∧
      ∀ u ∈ path, reachable u := by
  obtain ⟨path, chain⟩ := parentChain_exists closed decreasing valid
  have length := chain.length_le closed decreasing bounded valid
  exact ⟨path, chain.trace length, chain, chain.nodup closed decreasing valid, length,
    chain.all_reachable closed valid⟩

end Decreasing

#print axioms traceParentsFuel_sound
#print axioms traceParentsFuel_complete

end BuyAtBulkTight.WordRam
