import BuyAtBulkTight.Solver.OneRequestExecutionNative
import BuyAtBulkTight.Solver.ResidualPotentialMagnitude
import BuyAtBulkTight.External.MinCostFlow.Scaling.SignedTableLayout
import BuyAtBulkTight.External.MinCostFlow.Scaling.ModulePlacement
import BuyAtBulkTight.External.WordRAM.Tactic

set_option autoImplicit false

/-!
# The exact saturation-masked price from actual stored labels

This read-only WordRAM procedure loads two canonical sign/magnitude label
pairs and the retained rental and opening-unit cells. It computes the
nonnegative excess using unsigned arithmetic, then applies the exact test
opening < M. No path data or newly selected potential enters the result.
-/

namespace BuyAtBulkTight.Solver.ExecutableMaskedPrice

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine

def sign (z : ℤ) : ℕ := if z < 0 then 1 else 0

def excess (x y : ℤ) (rental : ℕ) : ℕ :=
  ((1 - sign x) * x.natAbs + sign y * y.natAbs) -
    (sign x * x.natAbs + (1 - sign y) * y.natAbs + rental)

def value (M opening rental : ℕ) (x y : ℤ) : ℕ :=
  (if opening < M then 1 else 0) * excess x y rental

theorem excess_cast (x y : ℤ) (rental : ℕ) :
    (excess x y rental : ℤ) = max (x - y - rental) 0 := by
  have absx : (x.natAbs : ℤ) = if x < 0 then -x else x := by
    split
    · exact Int.ofNat_natAbs_of_nonpos (by omega)
    · exact Int.natAbs_of_nonneg (by omega)
  have absy : (y.natAbs : ℤ) = if y < 0 then -y else y := by
    split
    · exact Int.ofNat_natAbs_of_nonpos (by omega)
    · exact Int.natAbs_of_nonneg (by omega)
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
    simp only [excess, sign, hx, hy, ↓reduceIte, Nat.sub_self, Nat.sub_zero,
      zero_mul, one_mul, zero_add, add_zero] at * <;> omega

theorem value_cast (M opening rental : ℕ) (x y : ℤ) :
    (value M opening rental x y : ℤ) =
      if M ≤ opening then 0 else max (x - y - rental) 0 := by
  by_cases saturated : M ≤ opening
  · simp only [value, show ¬ opening < M by omega, ↓reduceIte, zero_mul, Int.natCast_zero,
      saturated]
  · simp only [value, show opening < M by omega, ↓reduceIte, one_mul, saturated]
    exact excess_cast x y rental

/-- Arguments `[inputPair, outputPair, rentalCell, openingCell, M]`. -/
def body : Stmt :=
  .assign 5 (.load (.reg 0)) ;;
  .assign 6 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .assign 7 (.load (.reg 1)) ;;
  .assign 8 (.load (.bin .add (.reg 1) (.const 1))) ;;
  .assign 9 (.load (.reg 2)) ;;
  .assign 10 (.load (.reg 3)) ;;
  .assign 11 (.bin .add
    (.bin .mul (.bin .sub (.const 1) (.reg 5)) (.reg 6))
    (.bin .mul (.reg 7) (.reg 8))) ;;
  .assign 12 (.bin .add (.bin .add
    (.bin .mul (.reg 5) (.reg 6))
    (.bin .mul (.bin .sub (.const 1) (.reg 7)) (.reg 8))) (.reg 9)) ;;
  .ret (.bin .mul (.bin .lt (.reg 10) (.reg 4)) (.bin .sub (.reg 11) (.reg 12)))

def module : List Stmt := [body]

def program : Program := ⟨module⟩

def contract (w M opening rental : ℕ) (x y : ℤ) : Contract where
  pre args mem := ∃ inputPair outputPair rentalCell openingCell,
    args = [inputPair, outputPair, rentalCell, openingCell, M] ∧
    ListAt mem inputPair (encodeSignedPair x) ∧ ListAt mem outputPair (encodeSignedPair y) ∧
    mem rentalCell = rental ∧ mem openingCell = opening ∧
    inputPair + 1 < 2 ^ w ∧ outputPair + 1 < 2 ^ w ∧
    x.natAbs + y.natAbs + rental < 2 ^ w ∧ opening < 2 ^ w ∧ 1 < 2 ^ w
  post _ mem returned mem' := returned = value M opening rental x y ∧ mem' = mem
  cost _ _ := 200

theorem module_noRand : ∀ statement ∈ module, statement.NoRand := by
  intro statement member
  have same : statement = body := by simpa only [module, List.mem_singleton] using member
  subst statement
  simp only [body, Stmt.NoRand, and_self]

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b module) (M opening rental : ℕ) (x y : ℤ) :
    MeetsContract w host b (contract w M opening rental x y) := by
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨inputPair, outputPair, rentalCell, openingCell, rfl, inputAt, outputAt,
    rentalAt, openingAt, inputNextWord, outputNextWord, sumWord, openingWord, oneWord⟩ := pre
  have inputWord : inputPair < 2 ^ w := words inputPair (by simp)
  have outputWord : outputPair < 2 ^ w := words outputPair (by simp)
  have rentalCellWord : rentalCell < 2 ^ w := words rentalCell (by simp)
  have openingCellWord : openingCell < 2 ^ w := words openingCell (by simp)
  have MWord : M < 2 ^ w := words M (by simp)
  have xWord : x.natAbs < 2 ^ w := by omega
  have yWord : y.natAbs < 2 ^ w := by omega
  have rentalWord : rental < 2 ^ w := by omega
  have signxWord : sign x < 2 ^ w := by unfold sign; split <;> omega
  have signyWord : sign y < 2 ^ w := by unfold sign; split <;> omega
  have flipxWord : 1 - sign x < 2 ^ w := by omega
  have flipyWord : 1 - sign y < 2 ^ w := by omega
  have pxWord : (1 - sign x) * x.natAbs < 2 ^ w := by unfold sign; split <;> simp_all
  have nxWord : sign x * x.natAbs < 2 ^ w := by unfold sign; split <;> simp_all
  have pyWord : (1 - sign y) * y.natAbs < 2 ^ w := by unfold sign; split <;> simp_all
  have nyWord : sign y * y.natAbs < 2 ^ w := by unfold sign; split <;> simp_all
  have positiveWord : (1 - sign x) * x.natAbs + sign y * y.natAbs < 2 ^ w := by
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp only [sign, hx, hy, ↓reduceIte,
      Nat.sub_self, Nat.sub_zero, zero_mul, one_mul, zero_add, add_zero] <;> omega
  have negativePartialWord : sign x * x.natAbs + (1 - sign y) * y.natAbs < 2 ^ w := by
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp only [sign, hx, hy, ↓reduceIte,
      Nat.sub_self, Nat.sub_zero, zero_mul, one_mul, zero_add, add_zero] <;> omega
  have negativeWord : sign x * x.natAbs + (1 - sign y) * y.natAbs + rental < 2 ^ w := by
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp only [sign, hx, hy, ↓reduceIte,
      Nat.sub_self, Nat.sub_zero, zero_mul, one_mul, zero_add, add_zero] <;> omega
  have excessWord : excess x y rental < 2 ^ w := by unfold excess; omega
  have testWord : (if opening < M then 1 else 0 : ℕ) < 2 ^ w := by split <;> omega
  have valueWord : value M opening rental x y < 2 ^ w := by unfold value; split <;> simp_all
  obtain ⟨inputSign, inputRest⟩ := listAt_cons.mp inputAt
  obtain ⟨inputMagnitude, _⟩ := listAt_cons.mp inputRest
  obtain ⟨outputSign, outputRest⟩ := listAt_cons.mp outputAt
  obtain ⟨outputMagnitude, _⟩ := listAt_cons.mp outputRest
  change mem inputPair = sign x at inputSign
  change mem outputPair = sign y at outputSign
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := sign x) (by eval_expr) ?_
  refine runs_seq_assign_le (v := x.natAbs) (by eval_expr) ?_
  refine runs_seq_assign_le (v := sign y) (by eval_expr) ?_
  refine runs_seq_assign_le (v := y.natAbs) (by eval_expr) ?_
  refine runs_seq_assign_le (v := rental) (by eval_expr) ?_
  refine runs_seq_assign_le (v := opening) (by eval_expr) ?_
  refine runs_seq_assign_le (v := (1 - sign x) * x.natAbs + sign y * y.natAbs) (by eval_expr) ?_
  refine runs_seq_assign_le (v := sign x * x.natAbs + (1 - sign y) * y.natAbs + rental) (by eval_expr) ?_
  refine runs_ret_le (v := value M opening rental x y) ?_ ⟨rfl, rfl⟩ ?_
  · change _ = some ((if opening < M then 1 else 0) * excess x y rental)
    unfold excess
    eval_expr
  · simp only [contract, Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const]
    norm_num

theorem program_meetsContract (w M opening rental : ℕ) (x y : ℤ) :
    MeetsContract w program 0 (contract w M opening rental x y) :=
  meetsContract (hasAt_self module) M opening rental x y

end BuyAtBulkTight.Solver.ExecutableMaskedPrice

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Result

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {M : ℕ} {x : V → ℝ} {buying rental : V → ℤ} {s t : V}
local instance maskedPriceDecEq : DecidableEq V := Classical.decEq _
local instance maskedPriceDecRel : DecidableRel G.Adj := Classical.decRel _

/-- All arithmetic operands fit under an explicit polynomial bound on the
same recovered labels, including the rental added before truncation. -/
theorem price_operands_word_bound (result : Result G M x buying rental s t)
    (hM : 0 < M) (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (B w : ℕ) (buyingBound : ∀ v, (buying v).natAbs ≤ B)
    (rentalBound : ∀ v, (rental v).natAbs ≤ B)
    (word : (8 * Fintype.card V + 1) * B < 2 ^ w) (v : V) :
    (result.potential (v, false)).natAbs + (result.potential (v, true)).natAbs +
      (rental v).toNat < 2 ^ w := by
  have first := splitNetwork_recoveredPotential_natAbs_le G M x buying rental B buyingBound rentalBound
    (fun a => (result.first.flow a : ℝ)) (result.recovery hM grid cap) (v, false)
  have second := splitNetwork_recoveredPotential_natAbs_le G M x buying rental B buyingBound rentalBound
    (fun a => (result.first.flow a : ℝ)) (result.recovery hM grid cap) (v, true)
  change (result.potential (v, false)).natAbs ≤ 4 * Fintype.card V * B at first
  change (result.potential (v, true)).natAbs ≤ 4 * Fintype.card V * B at second
  have rent : (rental v).toNat ≤ B := by
    cases value_eq : rental v with
    | ofNat value =>
        have bound := rentalBound v
        rw [value_eq] at bound
        exact bound
    | negSucc value => exact Nat.zero_le _
  calc
    _ ≤ 4 * Fintype.card V * B + 4 * Fintype.card V * B + B := Nat.add_le_add (Nat.add_le_add first second) rent
    _ = (8 * Fintype.card V + 1) * B := by ring
    _ < 2 ^ w := word

/-- The actual recovered signed table supplies the two label pairs at
their original encoded split-vertex addresses. No copying or relabeling is
required for the final price call. -/
theorem price_pre_from_recovered_table (result : Result G M x buying rental s t)
    (v : V) (w : ℕ) {mem : ℕ → ℕ} (labels rentalCell openingCell : ℕ)
    (table : SignedTableAt mem labels
      (fun u : Fin (splitNetwork G M x buying rental s t).toInstance.n =>
        result.potential ((splitNetwork G M x buying rental s t).vertexEquiv.symm u)))
    (rentalAt : mem rentalCell = (rental v).toNat)
    (openingAt : mem openingCell = openingUnits M x v)
    (labelSpace : labels + 2 * (splitNetwork G M x buying rental s t).toInstance.n < 2 ^ w)
    (operandWord : (result.potential (v, false)).natAbs + (result.potential (v, true)).natAbs +
      (rental v).toNat < 2 ^ w)
    (openingWord : openingUnits M x v < 2 ^ w) (smallWords : 1 < 2 ^ w) :
    (ExecutableMaskedPrice.contract w M (openingUnits M x v) (rental v).toNat
      (result.potential (v, false)) (result.potential (v, true))).pre
      [labels + 2 * ((splitNetwork G M x buying rental s t).vertexEquiv (v, false)).val,
        labels + 2 * ((splitNetwork G M x buying rental s t).vertexEquiv (v, true)).val,
        rentalCell, openingCell, M] mem := by
  let N := splitNetwork G M x buying rental s t
  let u := N.vertexEquiv (v, false)
  let u' := N.vertexEquiv (v, true)
  have inputAt : ListAt mem (labels + 2 * u.val) (encodeSignedPair (result.potential (v, false))) := by
    simpa only [u, N, Equiv.symm_apply_apply] using table u
  have outputAt : ListAt mem (labels + 2 * u'.val) (encodeSignedPair (result.potential (v, true))) := by
    simpa only [u', N, Equiv.symm_apply_apply] using table u'
  have inputBound := u.isLt
  have outputBound := u'.isLt
  change labels + 2 * N.toInstance.n < 2 ^ w at labelSpace
  exact ⟨labels + 2 * u.val, labels + 2 * u'.val, rentalCell, openingCell, rfl,
    inputAt, outputAt, rentalAt, openingAt, by omega, by omega, operandWord, openingWord, smallWords⟩

/-- The word procedure's exact result is the same saturation-masked price
used by this result's primal/dual theorem. It reads this result's potential. -/
theorem price_machine_contract (result : Result G M x buying rental s t)
    (v : V) (nonnegative : 0 ≤ rental v) (w : ℕ) :
    let certified := ExecutableMaskedPrice.contract w M (openingUnits M x v) (rental v).toNat
      (result.potential (v, false)) (result.potential (v, true))
    MeetsContract w ExecutableMaskedPrice.program 0
      { pre := certified.pre
        post := fun _ mem returned mem' => (returned : ℤ) = result.price v ∧ mem' = mem
        cost := certified.cost } := by
  dsimp only
  have original := ExecutableMaskedPrice.program_meetsContract w M (openingUnits M x v)
    (rental v).toNat (result.potential (v, false)) (result.potential (v, true))
  intro args mem pos coins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos coins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ⟨?_, post.2⟩, bound⟩
  rw [post.1, ExecutableMaskedPrice.value_cast, Int.toNat_of_nonneg nonnegative]
  rfl

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Result

#print axioms BuyAtBulkTight.Solver.ExecutableMaskedPrice.meetsContract
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Result.price_machine_contract
