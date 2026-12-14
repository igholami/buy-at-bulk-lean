import BuyAtBulkTight.WordRam.DijkstraHopCost
import BuyAtBulkTight.WordRam.ParentTrace

/-! Simple paths extracted from the actual parent invariant of Dijkstra.
The encoding condition concerns input arc costs, rather than an assumed
shortest path or assumed terminating parent walk. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam.HopPerturbation
open MinCostFlow.LowStretch

/-- The two graphs share their actual arc records.  Only costs change, by the
explicit positive hop perturbation.  Values at unused arc indices do not matter. -/
structure Encoding (vertices : ℕ) (original transformed : AG) : Prop where
  lo : transformed.lo = original.lo
  hi : transformed.hi = original.hi
  hd : transformed.hd = original.hd
  ok : transformed.ok = original.ok
  costs : ∀ u k, original.lo u ≤ k → k < original.hi u →
    transformed.cs k = cost vertices (original.cs k)

theorem Encoding.perturbed_reach {vertices source target total hops : ℕ}
    {original transformed : AG} (encoding : Encoding vertices original transformed)
    (walk : WalkCost original source target total hops) :
    transformed.Reach source target ((vertices + 1) * total + hops) := by
  induction walk with
  | refl => simpa using (AG.Reach.refl (g := transformed) (s := source))
  | @step u v total hops arcCost walk arc ih =>
    obtain ⟨k, low, high, head, value, allowed⟩ := arc
    have edge : transformed.Arc u v (cost vertices arcCost) :=
      ⟨k, by simpa only [encoding.lo] using low, by simpa only [encoding.hi] using high,
        by simpa only [encoding.hd] using head,
        by rw [encoding.costs u k low high, value], by simpa only [encoding.ok] using allowed⟩
    convert AG.Reach.step ih edge using 1
    unfold cost
    ring

def incomingCost (original : AG) (source : ℕ) (parentArc : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v = source then 0 else original.cs (parentArc v)

section Parents
variable {vertices source infinity cur pos : ℕ} {original transformed : AG} {d : DS}
  {parent parentArc : ℕ → ℕ}
  (encoding : Encoding vertices original transformed)
  (invariant : transformed.Inv source infinity cur pos d)
  (parents : transformed.ParInv source infinity d parent parentArc)

include encoding parents

theorem parent_strict {v : ℕ} (valid : d.tent v < infinity) (different : v ≠ source) :
    d.tent (parent v) < d.tent v := by
  obtain ⟨_, low, high, _, _, sum⟩ := parents v different valid
  have arcCost := encoding.costs (parent v) (parentArc v)
    (by simpa only [encoding.lo] using low) (by simpa only [encoding.hi] using high)
  have positive := cost_positive vertices (original.cs (parentArc v))
  rw [arcCost] at sum
  omega

theorem parent_valid {v : ℕ} (valid : d.tent v < infinity) (different : v ≠ source) :
    d.tent (parent v) < infinity :=
  (parent_strict encoding parents valid different).trans valid

theorem parent_original_arc {v : ℕ} (valid : d.tent v < infinity) (different : v ≠ source) :
    original.Arc (parent v) v (original.cs (parentArc v)) := by
  obtain ⟨_, low, high, head, allowed, _⟩ := parents v different valid
  exact ⟨parentArc v, by simpa only [encoding.lo] using low,
    by simpa only [encoding.hi] using high, by simpa only [encoding.hd] using head,
    rfl, by simpa only [encoding.ok] using allowed⟩

include invariant in
theorem parentChain_original_walk {v : ℕ} {path : List ℕ}
    (chain : ParentChain parent source v path) (valid : d.tent v < infinity) :
    WalkCost original source v (path.map (incomingCost original source parentArc)).sum (path.length - 1) ∧
      d.tent v = (vertices + 1) * (path.map (incomingCost original source parentArc)).sum +
        (path.length - 1) := by
  induction chain with
  | root => simpa [incomingCost] using And.intro (WalkCost.refl (g := original) (source := source)) invariant.src
  | @step v tail different chain ih =>
    have parentValid := parent_valid encoding parents valid different
    obtain ⟨walk, value⟩ := ih parentValid
    have positive : 0 < tail.length := by
      cases tail with
      | nil => exact (chain.nonempty rfl).elim
      | cons _ _ => simp
    have arc := parent_original_arc encoding parents valid different
    obtain ⟨_, low, high, _, _, sum⟩ := parents v different valid
    have arcCost := encoding.costs (parent v) (parentArc v)
      (by simpa only [encoding.lo] using low) (by simpa only [encoding.hi] using high)
    constructor
    · convert WalkCost.step walk arc using 1
      · simp only [List.map_cons, List.sum_cons, incomingCost, different, ite_false]
        omega
      · simp only [List.length_cons]
        omega
    · simp only [List.map_cons, List.sum_cons, incomingCost, different, ite_false, List.length_cons]
      rw [arcCost, value] at sum
      unfold cost at sum
      have length : tail.length - 1 + 1 = tail.length := by omega
      calc
        d.tent v = (vertices + 1) * (List.map (incomingCost original source parentArc) tail).sum +
          (tail.length - 1) + ((vertices + 1) * original.cs (parentArc v) + 1) := sum.symm
        _ = (vertices + 1) * (original.cs (parentArc v) +
          (List.map (incomingCost original source parentArc) tail).sum) + tail.length := by
            rw [Nat.mul_add]
            omega
        _ = _ := by omega

include invariant in
/-- The actual parent trace, with proved vertex-count fuel, is simple and
minimizes original integer cost among all comparison walks of at most the
vertex count.  In particular it minimizes over every simple comparison path. -/
theorem extract_minimum_original (target : ℕ)
    (bounded : ∀ v, d.tent v < infinity → v < vertices)
    (done : d.sett cur → transformed.hi cur ≤ pos) (empty : d.Q = [])
    (valid : d.tent target < infinity) :
    ∃ path, traceParentsFuel vertices source parent target = some path ∧
      ParentChain parent source target path ∧ path.Nodup ∧ path.length ≤ vertices ∧
      (∀ v ∈ path, v < vertices) ∧
      WalkCost original source target (path.map (incomingCost original source parentArc)).sum
        (path.length - 1) ∧
      d.tent target = (vertices + 1) * (path.map (incomingCost original source parentArc)).sum +
        (path.length - 1) ∧
      ∀ total hops, WalkCost original source target total hops → hops ≤ vertices →
        (path.map (incomingCost original source parentArc)).sum ≤ total := by
  have closed : ∀ v, d.tent v < infinity → v ≠ source → d.tent (parent v) < infinity :=
    fun _ hv hn => parent_valid encoding parents hv hn
  have descending : ∀ v, d.tent v < infinity → v ≠ source → d.tent (parent v) < d.tent v :=
    fun _ hv hn => parent_strict encoding parents hv hn
  obtain ⟨path, result, chain, nodup, length, reachable⟩ :=
    traceParentsFuel_complete closed descending vertices target bounded valid
  obtain ⟨walk, value⟩ := parentChain_original_walk encoding invariant parents chain valid
  refine ⟨path, result, chain, nodup, length, fun v member => bounded v (reachable v member), walk, value, ?_⟩
  intro total hops comparison short
  have settled : d.sett target := by
    by_contra notSettled
    have queued := invariant.queued target notSettled valid
    simp only [empty, List.not_mem_nil] at queued
  have minimum := (invariant.path done (le_refl infinity) invariant.L_lt.le
    (by simp only [empty, List.not_mem_nil, false_implies, implies_true])
    (encoding.perturbed_reach comparison)).1 settled
  rw [value] at minimum
  exact original_le_of_perturbed_le vertices _ total _ hops short minimum

end Parents

#print axioms parentChain_original_walk
#print axioms extract_minimum_original

end BuyAtBulkTight.WordRam.HopPerturbation
