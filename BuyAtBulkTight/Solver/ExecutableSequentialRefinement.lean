import BuyAtBulkTight.Solver.ExecutableOrderedStepOutput

set_option autoImplicit false

/-!
# Refinement of the sequential transition by the actual ordered execution

A request family supplies explicit original vertex/dart orderings. Its
oracle uses the exact decoded first result and second-flow label traversal
of the physical request program. The final stored-price update represents
`ResourceSystem.nextOpening` for this same oracle. Thus the approximation
interface and the machine step share a response, rather than comparing two
independently selected optima. The family paths establish feasibility only;
the executed procedure retains compact arc flows and never enumerates them.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequential

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse

local instance sequentialDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance sequentialDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

structure Family (n h : ℕ) where
  graphs : Fin h → SimpleGraph (Fin n)
  source : Fin h → Fin n
  target : Fin h → Fin n
  buying : Fin n → ℤ
  rental : Fin h → Fin n → ℤ
  buying_nonnegative : ∀ v, 0 ≤ buying v
  rental_nonnegative : ∀ i v, 0 ≤ rental i v
  paths : ∀ i, (graphs i).Path (source i) (target i)
  dartCount : Fin h → ℕ
  dartOrder : ∀ i, (graphs i).Dart ≃ Fin (dartCount i)

variable {n h : ℕ} (family : Family n h)

local instance familyPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def Family.system := graphResourceSystem family.graphs family.source family.target family.buying family.rental
  family.buying_nonnegative family.rental_nonnegative

def Family.request (M : ℕ) (positive : 0 < M) (x : Fin n → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (bounded : ∀ v, 0 ≤ x v ∧ x v ≤ 2) (i : Fin h) :
    Request (family.graphs i) where
  M := M
  positive := positive
  opening := x
  nonnegative := fun v => (bounded v).1
  grid := grid
  cap := fun v => (bounded v).2
  buying := family.buying
  rental := family.rental i
  buying_nonnegative := family.buying_nonnegative
  rental_nonnegative := family.rental_nonnegative i
  source := family.source i
  target := family.target i
  path := family.paths i

/-- The path witness is mathematical decoding of the exact first machine
result; the price is the exact final masked traversal expression. -/
def Family.answer (M : ℕ) (positive : 0 < M) (solver : ExecutableMinCostFlow.Solver)
    (coins : ℕ → Bool) (i : Fin h) (x : Fin n → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (bounded : ∀ v, 0 ≤ x v ∧ x v ≤ 2) :
    family.system.ExcessResponse i x := by
  let input := family.request M positive x grid bounded i
  let order := family.dartOrder i
  exact {
    flow := pathFlow order input solver coins
    price := fun v => (price order input solver coins v : ℝ)
    price_nonneg := fun v => by exact_mod_cast price_nonnegative order input solver coins v
    price_le := fun v => by
      change (price order input solver coins v : ℝ) ≤ (input.buying v : ℝ)
      exact_mod_cast price_le_buying order input solver coins v
    saturated_zero := fun v large => by
      rw [price_cast order input solver coins v]
      have saturated : 1 ≤ input.opening v := large
      simp only [saturated, ↓reduceIte]
    primal_dual := by
      change (graphResourceSystem family.graphs family.source family.target family.buying family.rental
        family.buying_nonnegative family.rental_nonnegative).excessCost i x
          (pathFlow order input solver coins) = _
      erw [graphResourceSystem_excessCost]
      exact masked_identity order input solver coins }

/-- A proved oracle whose output identity is the physical ordered program. -/
def Family.oracle (M : ℕ) (positive : 0 < M) (solver : ExecutableMinCostFlow.Solver)
    (coins : ℕ → Bool) : family.system.ExcessOracle M where
  solve i x grid bounded := family.answer M positive solver coins i x grid bounded

def Family.gridRequest (c : Parameters) (i : Fin h) (x : GridOpening (Fin n) c) :
    Request (family.graphs i) :=
  family.request c.denominator c.positive x.value x.grid (x.bounded c) i

def Family.openingAnswer (c : Parameters) (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (i : Fin h) (x : GridOpening (Fin n) c) : family.system.ExcessResponse i x.value :=
  family.answer c.denominator c.positive solver coins i x.value x.grid (x.bounded c)

variable (c : Parameters) (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

theorem openingAnswer_flow (i : Fin h) (x : GridOpening (Fin n) c) :
    (family.openingAnswer c solver coins i x).flow =
      pathFlow (family.dartOrder i) (family.gridRequest c i x) solver coins := rfl

theorem openingAnswer_price (i : Fin h) (x : GridOpening (Fin n) c) (v : Fin n) :
    (family.openingAnswer c solver coins i x).price v =
      (price (family.dartOrder i) (family.gridRequest c i x) solver coins v : ℝ) := rfl

theorem openingResponse_eq (i : Fin h) (x : GridOpening (Fin n) c) :
    family.system.openingResponse c (family.oracle c.denominator c.positive solver coins) i x =
      family.openingAnswer c solver coins i x := rfl

/-- The existing `advance` transition uses this exact machine price. -/
theorem advance_value {K : ℕ} (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening (Fin n) c) (v : Fin n) :
    (family.system.advance c i x (family.openingAnswer c solver coins i x)).value v =
      (nextNumerator (family.dartOrder i) (family.gridRequest c i x) solver coins K v : ℝ) / c.denominator := by
  let input := family.gridRequest c i x
  have exactUpdate := next_numerator_exact (family.dartOrder i) input solver coins positive v
  rw [response_price] at exactUpdate
  change update c.denominator c.eta (x.value v)
    ((price (family.dartOrder i) input solver coins v : ℝ) / (family.buying v : ℝ)) = _
  rw [eta]
  exact exactUpdate

/-- The principal outer update definition is instantiated by the same
ordered oracle, with no second semantic response selection. -/
theorem nextOpening_value {K : ℕ} (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening (Fin n) c) (v : Fin n) :
    (family.system.nextOpening c (family.oracle c.denominator c.positive solver coins) i x).value v =
      (nextNumerator (family.dartOrder i) (family.gridRequest c i x) solver coins K v : ℝ) / c.denominator := by
  rw [← ResourceSystem.advance_response, openingResponse_eq]
  exact advance_value family c solver coins positive eta i x v

/-- Readback of the actually written update array equals the outer
sequential transition for the very oracle used in its approximation proof. -/
theorem stored_nextOpening {B K w heap returned : ℕ} {before after : ℕ → ℕ}
    (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening (Fin n) c)
    (post : ExecutableOrderedStep.Output (family.dartOrder i) (family.gridRequest c i x)
      solver coins B K w heap returned before after) (v : Fin n) :
    (after (returned - 3 * n + 3 * v.val) : ℝ) / c.denominator =
      (family.system.nextOpening c (family.oracle c.denominator c.positive solver coins) i x).value v := by
  rw [ExecutableOrderedStep.opening_cell (family.dartOrder i) (family.gridRequest c i x) solver coins post v]
  exact (nextOpening_value family c solver coins positive eta i x v).symm

/-- One complete physical step refines the outer update and retains the
exact array/response linkage and the proved uniform instruction count. -/
theorem step_contract (B K w : ℕ) (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening (Fin n) c)
    (buyingBound : ∀ v, (family.buying v).natAbs ≤ B)
    (rentalBound : ∀ v, (family.rental i v).natAbs ≤ B) :
    let input := family.gridRequest c i x
    let certified := ExecutableOrderedStep.contract (family.dartOrder i) input solver coins B K w
    MeetsContract w (ExecutableOrderedStep.program solver) 0
      { pre := certified.pre
        post := fun args before returned after => certified.post args before returned after ∧
          ∀ v, (after (returned - 3 * n + 3 * v.val) : ℝ) / c.denominator =
            (family.system.nextOpening c (family.oracle c.denominator c.positive solver coins) i x).value v
        cost := certified.cost } := by
  dsimp only
  have original := ExecutableOrderedStep.program_meetsContract (family.dartOrder i)
    (family.gridRequest c i x) solver coins B K w buyingBound rentalBound
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  exact ⟨body, bodyAt, outcome, finalState, cost, run, ⟨post,
    fun v => stored_nextOpening family c solver coins positive eta i x post v⟩, bound⟩

end BuyAtBulkTight.Solver.ExecutableSequential

#print axioms BuyAtBulkTight.Solver.ExecutableSequential.Family.oracle
#print axioms BuyAtBulkTight.Solver.ExecutableSequential.nextOpening_value
#print axioms BuyAtBulkTight.Solver.ExecutableSequential.step_contract
