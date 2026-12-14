import BuyAtBulkTight.Solver.ExecutablePriceArray

set_option autoImplicit false

/-!
# The scanned price array is the same result's complete price vector

Each query records the two encoded split-vertex indices and the addresses
of its retained coefficients. The procedure loads the recovered trailer
pointer; this file identifies its ordered output with `Result.price` for
every queried original vertex. Construction of the query records is a
separate input-layout task and is not charged by the scan contract.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableResultPrices

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine Sequential Sequential.OneRequestExecution

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {M : ℕ} {x : V → ℝ} {buying rental : V → ℤ} {s t : V}
local instance resultPriceQueriesDecEq : DecidableEq V := Classical.decEq _
local instance resultPriceQueriesDecRel : DecidableRel G.Adj := Classical.decRel _

def query (G : SimpleGraph V) (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ)
    (s t : V) (rentalCell openingCell : V → ℕ) (v : V) :
    ExecutablePriceArray.Query (splitNetwork G M x buying rental s t).toInstance.n where
  inputVertex := (splitNetwork G M x buying rental s t).vertexEquiv (v, false)
  outputVertex := (splitNetwork G M x buying rental s t).vertexEquiv (v, true)
  rentalCell := rentalCell v
  openingCell := openingCell v
  rental := (rental v).toNat
  opening := openingUnits M x v

def queries (G : SimpleGraph V) (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ)
    (s t : V) (rentalCell openingCell : V → ℕ) (vertices : List V) :
    List (ExecutablePriceArray.Query (splitNetwork G M x buying rental s t).toInstance.n) :=
  vertices.map (query G M x buying rental s t rentalCell openingCell)

def labels (result : Result G M x buying rental s t) :
    Fin (splitNetwork G M x buying rental s t).toInstance.n → ℤ :=
  fun u => result.potential ((splitNetwork G M x buying rental s t).vertexEquiv.symm u)

theorem query_price (result : Result G M x buying rental s t)
    (rentalCell openingCell : V → ℕ) (v : V) (nonnegative : 0 ≤ rental v) :
    (query G M x buying rental s t rentalCell openingCell v).price M (labels result) = (result.price v).toNat := by
  have same : (((query G M x buying rental s t rentalCell openingCell v).price M (labels result)) : ℤ) =
      result.price v := by
    simp only [query, ExecutablePriceArray.Query.price, labels, Equiv.symm_apply_apply,
      ExecutableMaskedPrice.value_cast, Int.toNat_of_nonneg nonnegative, Result.price, Result.rawPrice]
  simpa only [Int.toNat_natCast] using congrArg Int.toNat same

theorem output_words (result : Result G M x buying rental s t)
    (rentalCell openingCell : V → ℕ) (vertices : List V) (nonnegative : ∀ v ∈ vertices, 0 ≤ rental v) :
    ExecutablePriceArray.outputWords M (labels result)
      (queries G M x buying rental s t rentalCell openingCell vertices) =
      vertices.map (fun v => (result.price v).toNat) := by
  simp only [ExecutablePriceArray.outputWords, queries, List.map_map]
  apply List.map_congr_left
  intro v member
  exact query_price result rentalCell openingCell v (nonnegative v member)

/-- Every output cell is the exact price consumed by the same result's
primal/dual correctness theorem, in the requested vertex order. -/
theorem price_array_contract (result : Result G M x buying rental s t)
    (rentalCell openingCell : V → ℕ) (vertices : List V) (nonnegative : ∀ v ∈ vertices, 0 ≤ rental v) (w : ℕ) :
    let qs := queries G M x buying rental s t rentalCell openingCell vertices
    let certified := ExecutablePriceArray.contract w M (labels result) qs
    MeetsContract w ExecutablePriceArray.program 0
      { pre := certified.pre
        post := fun args mem returned mem' =>
          returned = args.getD 4 0 + vertices.length ∧
          ListAt mem' (args.getD 4 0) (vertices.map (fun v => (result.price v).toNat)) ∧
          ∀ address, address < args.getD 4 0 ∨ args.getD 4 0 + vertices.length ≤ address →
            mem' address = mem address
        cost := certified.cost } := by
  dsimp only
  have original := ExecutablePriceArray.program_meetsContract w M (labels result)
    (queries G M x buying rental s t rentalCell openingCell vertices)
  have same := output_words result rentalCell openingCell vertices nonnegative
  intro args mem pos coins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := original args mem pos coins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, bound⟩
  simp only [ExecutablePriceArray.contract] at post
  rw [same] at post
  simpa only [queries, List.length_map] using post

end BuyAtBulkTight.Solver.ExecutableResultPrices

#print axioms BuyAtBulkTight.Solver.ExecutableResultPrices.price_array_contract
