import BuyAtBulkTight.WordRam.DijkstraParentPaths
import BuyAtBulkTight.External.MinCostFlow.LowStretch.ProgDijRun
import BuyAtBulkTight.External.MinCostFlow.LowStretch.ProgDijStep
import BuyAtBulkTight.External.MinCostFlow.LowStretch.ProgRelax
import BuyAtBulkTight.External.MinCostFlow.LowStretch.ProgPQClear

/-! A closed deterministic Dijkstra program and consequences for the actual
distance and parent arrays it writes.  No shortest-path oracle is supplied.
The seven procedures include the queue initializer; its linear initialization
does not traverse the unused capacity of the class queues. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM MinCostFlow.LowStretch

def dijkstraProgram : Program :=
  ⟨[dijRun 1 2, pqPush 5, dijStep 3 4, pqPop 5, relaxAll 1, ttUpdate, pqClear]⟩

private theorem singleton_placement {p : Program} {f : ℕ} {body : Stmt}
    (placed : p.procs[f]? = some body) : p.HasAt f [body] := by
  intro i bound
  have zero : i = 0 := by simpa only [List.length_singleton, Nat.lt_one_iff] using bound
  subst i
  simpa only [Nat.add_zero, List.getElem_cons_zero] using placed

theorem dijkstraProgram_meets (w : ℕ) : MeetsContract w dijkstraProgram 0 (dijRunC w) := by
  have tree : MeetsContract w dijkstraProgram 5 (ttUpdateC w) :=
    ttUpdate_spec (singleton_placement (by rfl))
  have push : MeetsContract w dijkstraProgram 1 (pqPushC w) :=
    pqPush_spec (singleton_placement (by rfl)) tree
  have pop : MeetsContract w dijkstraProgram 3 (pqPopC w) :=
    pqPop_spec (singleton_placement (by rfl)) tree
  have relax : MeetsContract w dijkstraProgram 4 (relaxAllC w) :=
    relaxAll_spec (singleton_placement (by rfl)) push
  have step : MeetsContract w dijkstraProgram 2 (dijStepC w) :=
    dijStep_spec (singleton_placement (by rfl)) pop relax
  exact dijRun_spec (singleton_placement (by rfl)) push step

theorem dijkstraProgram_clear_meets (w : ℕ) :
    MeetsContract w dijkstraProgram 6 (pqClearC w) :=
  pqClear_spec (singleton_placement (by rfl))

theorem dijkstra_runCost_bound {w : ℕ} {L : DL} {memory : ℕ → ℕ} {nodes : Finset ℕ}
    (shape : L.Shape w memory nodes) (scratch source : ℕ) :
    runCost (L.argsS scratch source) memory ≤
      (200 * (Nat.log 2 L.J + 2) + 2000) * (L.A + L.NN + 1) := by
  have count : nodes.card ≤ L.NN := by
    have subset : nodes ⊆ Finset.range L.NN := by
      intro v member
      exact Finset.mem_range.mpr (((shape.ok_iff v).mpr member).1)
    simpa only [Finset.card_range] using Finset.card_le_card subset
  have bound : L.nodeSum memory ≤ L.A + L.NN := by
    rw [DL.nodeSum_eq shape, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have budget := shape.budget
    omega
  change (200 * (Nat.log 2 L.J + 2) + 2000) * (L.nodeSum memory + 1) ≤ _
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right bound 1)

theorem dijkstraProgram_deterministic : dijkstraProgram.IsDeterministic := by
  simp only [dijkstraProgram, Program.IsDeterministic, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  exact ⟨dijRun_noRand 1 2, pqPush_noRand 5, dijStep_noRand 3 4, pqPop_noRand 5,
    relaxAll_noRand 1, ttUpdate_noRand, pqClear_noRand⟩

/-- Empty final queues make the actual stored tentative distance finite
exactly when a walk with cost below the sentinel exists. -/
theorem dijkstra_runPost_reachable {w : ℕ} {G : RunG} {args : List ℕ}
    {before after : ℕ → ℕ} {value target : ℕ}
    (post : runPost w G args before value after) (allowed : target ∈ G.Nodes) :
    G.L.tentOf after target < G.L.INF ↔
      ∃ cost, (G.L.g before).Reach G.s target cost ∧ cost < G.L.INF := by
  obtain ⟨x, state, queues⟩ := post
  obtain ⟨_, representation, invariant, done, _⟩ := state
  have empty : x.1.Q = [] := by
    rw [representation.Q, show x.2.1 = (fun _ => []) from funext queues]
    simp [pqAll]
  have targetValue : x.1.tent target = G.L.tentOf after target := by
    simp only [representation.tent, allowed, ite_true]
  constructor
  · intro valid
    exact ⟨x.1.tent target, invariant.reach target (by rwa [targetValue]), by rwa [targetValue]⟩
  · rintro ⟨cost, walk, bound⟩
    have minimum := invariant.path done (le_refl G.L.INF) invariant.L_lt.le
      (by simp only [empty, List.not_mem_nil, false_implies, implies_true]) walk
    have settled : x.1.sett target := by
      by_contra absent
      exact (Nat.not_le_of_lt bound) (minimum.2 absent)
    rw [← targetValue]
    exact (minimum.1 settled).trans_lt bound

/-- For perturbed integer arc records, the actual final parent array yields
a simple minimum-original-cost path.  The input premises are the graph
encoding, the target membership, and its stored finite-distance test. -/
theorem dijkstra_runPost_parent_path {w : ℕ} {G : RunG} {args : List ℕ}
    {before after : ℕ → ℕ} {value target : ℕ} {original : AG}
    (post : runPost w G args before value after)
    (encoding : HopPerturbation.Encoding G.L.NN original (G.L.g before))
    (allowed : target ∈ G.Nodes) (valid : G.L.tentOf after target < G.L.INF) :
    ∃ path, traceParentsFuel G.L.NN G.s (G.L.par after) target = some path ∧
      ParentChain (G.L.par after) G.s target path ∧ path.Nodup ∧ path.length ≤ G.L.NN ∧
      (∀ v ∈ path, v < G.L.NN) ∧
      HopPerturbation.WalkCost original G.s target
        (path.map (HopPerturbation.incomingCost original G.s (G.L.parc after))).sum (path.length - 1) ∧
      G.L.tentOf after target = (G.L.NN + 1) *
        (path.map (HopPerturbation.incomingCost original G.s (G.L.parc after))).sum + (path.length - 1) ∧
      ∀ total hops, HopPerturbation.WalkCost original G.s target total hops → hops ≤ G.L.NN →
        (path.map (HopPerturbation.incomingCost original G.s (G.L.parc after))).sum ≤ total := by
  obtain ⟨x, state, queues⟩ := post
  obtain ⟨shape, representation, invariant, done, _, parents, _⟩ := state
  have empty : x.1.Q = [] := by
    rw [representation.Q, show x.2.1 = (fun _ => []) from funext queues]
    simp [pqAll]
  have targetValue : x.1.tent target = G.L.tentOf after target := by
    simp only [representation.tent, allowed, ite_true]
  have bounded : ∀ v, x.1.tent v < G.L.INF → v < G.L.NN := by
    intro v finite
    have member : v ∈ G.Nodes := by
      by_contra absent
      simp only [representation.tent, absent, ite_false] at finite
      exact (Nat.lt_irrefl _) finite
    exact ((shape.ok_iff v).mpr member).1
  obtain ⟨path, result, chain, nodup, length, vertices, walk, label, minimum⟩ :=
    HopPerturbation.extract_minimum_original encoding invariant parents target bounded done empty
      (by rwa [targetValue])
  exact ⟨path, result, chain, nodup, length, vertices, walk, by rwa [targetValue] at label, minimum⟩

#print axioms dijkstraProgram_meets
#print axioms dijkstra_runPost_reachable
#print axioms dijkstra_runPost_parent_path

end BuyAtBulkTight.WordRam
