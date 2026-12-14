import BuyAtBulkTight.Solver.SequentialGraphOracle
import BuyAtBulkTight.Solver.PerturbedFlowBits
import BuyAtBulkTight.Solver.OneRequestExecution

set_option autoImplicit false

/-! The proved one-request construction discharges the sequential oracle
interface, retaining its rational paths and integral returned prices. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V]
local instance oracleConstructDecEq : DecidableEq V := Classical.decEq _
local instance oracleConstructDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

structure GraphExcessData (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    (buying rental : V → ℤ) (x : V → ℝ) (M : ℕ) where
  flow : UnitFlow (G.Path s t)
  price : V → ℝ
  flow_rational : ∀ p, ∃ q : ℚ, flow.mass p = q
  flow_grid : ∀ p, OnGrid M (flow.mass p)
  flow_sparse : (Finset.univ.filter fun p => flow.mass p ≠ 0).card ≤ Fintype.card G.Dart+1
  price_integral : ∀ v, ∃ z : ℤ, price v = z
  price_nonneg : ∀ v, 0 ≤ price v
  price_le : ∀ v, price v ≤ (buying v : ℝ)
  primal_dual : graphExcessCost G buying rental x flow =
    graphDistance G s t (fun v => (rental v : ℝ)+price v) - ∑ v, price v*x v

/-- A displayed path distribution together with the actual optimal lift. -/
structure GraphPathData (G : SimpleGraph V) (s t : V)
    (buying rental : V → ℤ) (x : V → ℝ) (M : ℕ) where
  flow : UnitFlow (G.Path s t)
  onGrid : ∀ p, OnGrid M (flow.mass p)
  sparse : (Finset.univ.filter fun p => flow.mass p ≠ 0).card ≤ Fintype.card G.Dart+1
  optimal : (splitNetwork G M x buying rental s t).Optimal (liftedFlow G M x flow)

/-- On the maintained range, select the paper's perturbed-flow witness.
The unrestricted branch preserves the earlier general interface. -/
def graphPathData (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) : GraphPathData G s t buying rental x M := by
  classical
  exact if cap : ∀ v, x v ≤ 2 then
    let witness := Classical.choice (exists_perturbed_path_solution G hM x hx grid cap
      buying rental hb ha (Classical.choice (inferInstance : Nonempty (G.Path s t))))
    ⟨witness.paths, witness.onGrid, witness.sparse, witness.liftOptimal⟩
  else
    let witness := optimal_grid_path_lift G hM x hx grid buying rental hb ha
      (Classical.choice (inferInstance : Nonempty (G.Path s t)))
    ⟨Classical.choose witness, (Classical.choose_spec witness).1,
      (Classical.choose_spec witness).2.1, (Classical.choose_spec witness).2.2⟩

theorem graphPathData_flow_of_bounded (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (graphPathData G s t hM x hx grid buying rental hb ha).flow =
      (Classical.choice (exists_perturbed_path_solution G hM x hx grid cap
        buying rental hb ha (Classical.choice (inferInstance : Nonempty (G.Path s t))))).paths := by
  classical
  simp only [graphPathData, dite_eq_left cap]

/-- The auxiliary optimum and integer label traversal associated with the
same displayed path distribution. -/
def graphPathRecovery (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (splitNetwork G M x buying rental s t).PotentialRecovery
      (liftedFlow G M x (graphPathData G s t hM x hx grid buying rental hb ha).flow) :=
  Classical.choice ((splitNetwork G M x buying rental s t).exists_potential_recovery
    (liftedFlow G M x (graphPathData G s t hM x hx grid buying rental hb ha).flow)
    (graphPathData G s t hM x hx grid buying rental hb ha).optimal)

/-- The returned fields retain the displayed path witness and the actual
integer label traversal of the auxiliary residual network. -/
def graphExcessData (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) : GraphExcessData G s t buying rental x M := by
  let output := graphPathData G s t hM x hx grid buying rental hb ha
  let recovery := graphPathRecovery G s t hM x hx grid buying rental hb ha
  let y := (splitNetwork G M x buying rental s t).recoveredPotential
    (liftedFlow G M x output.flow) recovery.routing
  have forward : ∀ e, liftedFlow G M x output.flow e < (splitCapacity G M x e : ℝ) →
      y (splitTail G e)-y (splitHead G e) ≤ splitCost G buying rental e := recovery.forward
  have reverse : ∀ e, 0 < liftedFlow G M x output.flow e →
      splitCost G buying rental e ≤ y (splitTail G e)-y (splitHead G e) := by
    intro e he
    apply recovery.reverse e
    simpa only [splitNetwork, Int.cast_zero] using he
  have identities := graph_excess_of_potential G s t hM x hx grid buying rental hb
    output.flow y forward reverse
  exact {
    flow := output.flow
    price := splitPrice rental y
    flow_rational := by
      intro path
      obtain ⟨k,equal⟩ := output.onGrid path
      exact ⟨(k : ℚ)/M,by simpa only [Rat.cast_div,Rat.cast_natCast] using equal⟩
    flow_grid := output.onGrid
    flow_sparse := output.sparse
    price_integral := splitPrice_integral rental y
    price_nonneg := fun v => (identities.1 v).1
    price_le := fun v => (identities.1 v).2
    primal_dual := identities.2 }

/-- The compact two-result computation.  Its retained fields are the first
integral arc flow and the integral result on that flow's residual recovery
network.  The path decoder is not a field of this computation. -/
def graphExecution (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) :
    OneRequestExecution.Result G M x buying rental s t :=
  OneRequestExecution.run G hM x hx grid buying rental
    (Classical.choice (inferInstance : Nonempty (G.Path s t)))

/-- Semantic graph-model view of an identified compact result.  Only this
view decodes the path distribution; the compact computation retains arc
flows and obtains its prices directly from the second result's traversal. -/
def graphExcessDataOfExecution (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v)
    (execution : OneRequestExecution.Result G M x buying rental s t) :
    GraphExcessData G s t buying rental x M := by
  have paths := execution.pathFlow_spec hM
  have identity := execution.raw_identity hM hx grid cap hb ha
  exact {
    flow := execution.pathFlow hM
    price := splitPrice rental execution.potential
    flow_rational := by
      intro p
      obtain ⟨k, equal⟩ := paths.1 p
      exact ⟨(k : ℚ) / M, by simpa only [Rat.cast_div, Rat.cast_natCast] using equal⟩
    flow_grid := paths.1
    flow_sparse := paths.2.1
    price_integral := splitPrice_integral rental execution.potential
    price_nonneg := fun v => (identity.1 v).1
    price_le := fun v => (identity.1 v).2
    primal_dual := identity.2 }

/-- The maintained bounded states use the two-result compact composition.
The earlier unrestricted mathematical interface remains available in the
other branch.  This is the semantic view used by the sparse oracle. -/
def executingGraphExcessData (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    GraphExcessData G s t buying rental x M := by
  classical
  exact if cap : ∀ v, x v ≤ 2 then
    graphExcessDataOfExecution G s t hM x hx grid cap buying rental hb ha
      (graphExecution G s t hM x hx grid buying rental)
  else graphExcessData G s t hM x hx grid buying rental hb ha

theorem executingGraphExcessData_of_bounded (G : SimpleGraph V) (s t : V)
    [Nonempty (G.Path s t)] {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (buying rental : V → ℤ) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    executingGraphExcessData G s t hM x hx grid buying rental hb ha =
      graphExcessDataOfExecution G s t hM x hx grid cap buying rental hb ha
        (graphExecution G s t hM x hx grid buying rental) := by
  simp only [executingGraphExcessData, dite_eq_left cap]

theorem executingGraphExcessData_flow_of_bounded (G : SimpleGraph V) (s t : V)
    [Nonempty (G.Path s t)] {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (buying rental : V → ℤ) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (executingGraphExcessData G s t hM x hx grid buying rental hb ha).flow =
      (graphExecution G s t hM x hx grid buying rental).pathFlow hM := by
  rw [executingGraphExcessData_of_bounded G s t hM x hx grid cap]
  rfl

/-- This price is recovered on the raw first result, rather than on its
canonical relift.  Saturation is applied by the response adapter. -/
theorem executingGraphExcessData_price_of_bounded (G : SimpleGraph V) (s t : V)
    [Nonempty (G.Path s t)] {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (buying rental : V → ℤ) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (executingGraphExcessData G s t hM x hx grid buying rental hb ha).price =
      splitPrice rental (graphExecution G s t hM x hx grid buying rental).potential := by
  rw [executingGraphExcessData_of_bounded G s t hM x hx grid cap]
  rfl

/-- Equality to the same bounded perturbed witness, not merely existence of
some equally good routing. -/
theorem graphExcessData_flow_of_bounded (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (graphExcessData G s t hM x hx grid buying rental hb ha).flow =
      (Classical.choice (exists_perturbed_path_solution G hM x hx grid cap
        buying rental hb ha (Classical.choice (inferInstance : Nonempty (G.Path s t))))).paths :=
  graphPathData_flow_of_bounded G s t hM x hx grid cap buying rental hb ha

/-- The returned prices use the integer traversal attached to the same
path lift; no independent selection of a price certificate occurs. -/
theorem graphExcessData_price_eq_recovered (G : SimpleGraph V) (s t : V)
    [Nonempty (G.Path s t)] {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    (graphExcessData G s t hM x hx grid buying rental hb ha).price =
      splitPrice rental ((splitNetwork G M x buying rental s t).recoveredPotential
        (liftedFlow G M x (graphPathData G s t hM x hx grid buying rental hb ha).flow)
        (graphPathRecovery G s t hM x hx grid buying rental hb ha).routing) := rfl

/-- Exact encoding and support bounds for the actual returned bounded-state
flow, with its optimal acyclic lift. -/
theorem graphExcessData_bounded_encoding (G : SimpleGraph V) (s t : V)
    [Nonempty (G.Path s t)] {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (buying rental : V → ℤ) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    let output := graphExcessData G s t hM x hx grid buying rental hb ha
    ∃ k : G.Path s t → ℕ,
      (∑ p, k p) = M ∧
      (∀ p, k p ≤ M ∧ output.flow.mass p = (k p : ℝ)/M ∧
        (BuyAtBulk.Computation.Rational.Code.ofRat ((k p : ℚ)/M)).bits ≤ 2*M.size+2) ∧
      (Finset.univ.filter fun p => output.flow.mass p ≠ 0).card ≤ min M (Fintype.card G.Dart+1) ∧
      (splitNetwork G M x buying rental s t).SupportAcyclic (liftedFlow G M x output.flow) := by
  classical
  dsimp only
  let witness := Classical.choice (exists_perturbed_path_solution G hM x hx grid cap
    buying rental hb ha (Classical.choice (inferInstance : Nonempty (G.Path s t))))
  have flow_eq : (graphExcessData G s t hM x hx grid buying rental hb ha).flow = witness.paths :=
    graphExcessData_flow_of_bounded G s t hM x hx grid cap buying rental hb ha
  refine ⟨witness.pathNumerator, witness.pathNumerator_total hM, ?_, ?_, ?_⟩
  · intro p
    refine ⟨witness.pathNumerator_le hM p, ?_, witness.pathMassRat_bits hM p⟩
    rw [flow_eq]
    exact witness.pathNumerator_value p
  · rw [flow_eq]
    exact witness.positive_path_card_le hM
  · rw [flow_eq]
    exact witness.liftAcyclic

variable {h : ℕ} (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℤ) (rental : Fin h → V → ℤ)
  (hb : ∀ v, 0 ≤ buying v) (ha : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty ((graphs i).Path (source i) (target i))]

/-- An actual excess-flow oracle for the complete simple-path graph model. -/
def graphExcessOracle (M : ℕ) (hM : 0 < M) :
    (graphResourceSystem graphs source target buying rental hb ha).ExcessOracle M where
  solve i x grid bounds :=
    let data := graphExcessData (graphs i) (source i) (target i) hM x (fun v => (bounds v).1) grid buying (rental i) hb (ha i)
    responseFromGraphIdentity graphs source target buying rental hb ha i x data.flow data.price
      data.price_nonneg data.price_le data.primal_dual

/-- The final response keeps the displayed flow's recovered price and then
applies exactly the paper's saturation mask. -/
theorem graphExcessOracle_price_eq_recovered (M : ℕ) (hM : 0 < M) (i : Fin h)
    (x : V → ℝ) (grid : ∀ v, OnGrid M (x v))
    (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) (v : V) :
    let pathData := graphPathData (graphs i) (source i) (target i) hM x
      (fun w => (bounds w).1) grid buying (rental i) hb (ha i)
    let recovery := graphPathRecovery (graphs i) (source i) (target i) hM x
      (fun w => (bounds w).1) grid buying (rental i) hb (ha i)
    let potential := (splitNetwork (graphs i) M x buying (rental i) (source i) (target i)).recoveredPotential
      (liftedFlow (graphs i) M x pathData.flow) recovery.routing
    ((graphExcessOracle graphs source target buying rental hb ha M hM).solve i x grid bounds).price v =
      if 1 ≤ x v then 0 else splitPrice (rental i) potential v := rfl

theorem graphExcessOracle_flow_rational (M : ℕ) (hM : 0 < M) (i : Fin h) (x : V → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2)
    (p : (graphs i).Path (source i) (target i)) :
    ∃ q : ℚ, ((graphExcessOracle graphs source target buying rental hb ha M hM).solve i x grid bounds).flow.mass p = q := by
  exact (graphExcessData (graphs i) (source i) (target i) hM x (fun v => (bounds v).1)
    grid buying (rental i) hb (ha i)).flow_rational p

theorem graphExcessOracle_price_integral (M : ℕ) (hM : 0 < M) (i : Fin h) (x : V → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) (v : V) :
    ∃ z : ℤ, ((graphExcessOracle graphs source target buying rental hb ha M hM).solve i x grid bounds).price v = z := by
  let data := graphExcessData (graphs i) (source i) (target i) hM x (fun v => (bounds v).1)
    grid buying (rental i) hb (ha i)
  change ∃ z : ℤ, (if 1 ≤ x v then 0 else data.price v) = (z : ℝ)
  by_cases hv : 1 ≤ x v
  · exact ⟨0,by simp [hv]⟩
  · simpa only [hv,ite_false] using data.price_integral v

theorem graphExcessOracle_flow_grid (M : ℕ) (hM : 0 < M) (i : Fin h) (x : V → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2)
    (p : (graphs i).Path (source i) (target i)) :
    OnGrid M (((graphExcessOracle graphs source target buying rental hb ha M hM).solve i x grid bounds).flow.mass p) := by
  exact (graphExcessData (graphs i) (source i) (target i) hM x (fun v => (bounds v).1)
    grid buying (rental i) hb (ha i)).flow_grid p

theorem graphExcessOracle_flow_sparse (M : ℕ) (hM : 0 < M) (i : Fin h) (x : V → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (bounds : ∀ v, 0 ≤ x v ∧ x v ≤ 2) :
    (Finset.univ.filter fun p =>
      ((graphExcessOracle graphs source target buying rental hb ha M hM).solve i x grid bounds).flow.mass p ≠ 0).card ≤
        Fintype.card (graphs i).Dart+1 := by
  exact (graphExcessData (graphs i) (source i) (target i) hM x (fun v => (bounds v).1)
    grid buying (rental i) hb (ha i)).flow_sparse

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.graphExcessOracle
#print axioms BuyAtBulkTight.Solver.Sequential.graph_excess_identity
