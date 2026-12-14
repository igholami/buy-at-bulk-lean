import BuyAtBulkTight.External.MinCostFlow.Num.PackWord
import BuyAtBulkTight.External.WordRAM.Tactic
import BuyAtBulkTight.External.WordRAM.Memory

set_option autoImplicit false

/-!
# Packing output limbs with an input-supplied base

This proof adapts `MinCostFlow/Num/PackWord.lean` from
mahdi-jfri/MinCostFlowAlmostLinear, commit
ed429e34c6c83449d922cad76e1cb47f26d7c4bf, Apache-2.0, by Mahdi JafariRaviz.
The original module and license are retained under `External/MinCostFlow`.

The adaptation passes the base as the third argument. Thus the machine
syntax is fixed across inputs of different limb widths. The procedure is
read-only and packs an unsigned value only when the complete value fits
the host word; the proof bounds every intermediate product by that value.
-/

namespace BuyAtBulkTight.Solver.ExecutableFlowDecoder

open WordRAM MinCostFlow.Num

/-- Arguments `[address, length, base]`; return the packed unsigned value. -/
def packBody (self : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.const 0))
    (.call 3 self [.bin .add (.reg 0) (.const 1),
      .bin .sub (.reg 1) (.const 1), .reg 2] ;;
     .ret (.bin .add (.load (.reg 0)) (.bin .mul (.reg 2) (.reg 3))))

def packModule (b : ℕ) : List Stmt := [packBody b]

def packContract (w h : ℕ) : Contract where
  pre args mem := ∃ a L, args = [a, L, base h] ∧ a + L < 2 ^ w ∧
    Valid mem a h L ∧ unsignedVal mem a h L < 2 ^ w
  post args mem value mem' := mem' = mem ∧
    value = unsignedVal mem (args.getD 0 0) h (args.getD 1 0)
  cost args _ := 35 * args.getD 1 0 + 6

theorem packBody_noRand (b : ℕ) : (packBody b).NoRand := by
  simp [packBody, Stmt.NoRand]

/-- The same fixed procedure handles every fitting input base. -/
theorem pack_meetsContract {w h b : ℕ} {program : Program}
    (smallWords : 1 < 2 ^ w) (installed : program.HasAt b (packModule b)) :
    MeetsContract w program b (packContract w h) := by
  apply meetsContract_of_rec (fun args _ => args.getD 1 0) installed.head
  intro k induction args mem pos coins words pre step
  rcases pre with ⟨a, L, rfl, addressBound, valid, valueBound⟩
  change L = k at step
  subst k
  have addressWord : a < 2 ^ w := words a (by simp)
  have lengthWord : L < 2 ^ w := words L (by simp)
  have baseWord : base h < 2 ^ w := words (base h) (by simp)
  apply runs_start_le
  unfold packBody
  wram_step
  · have empty : L = 0 := by simpa [startState] using hcond
    subst L
    refine runs_ret_le (by eval_expr) ?_ ?_
    · exact ⟨rfl, rfl⟩
    · simp only [packContract, List.getD_cons_zero, List.getD_cons_succ,
        Expr.size_bin, Expr.size_reg, Expr.size_const]
      omega
  · have nonempty : L ≠ 0 := by simpa [startState] using hcond
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonempty
    have lengthWord' : M < 2 ^ w := by omega
    obtain ⟨lowValid, tailValid⟩ := valid_succ.mp valid
    have tailBound : unsignedVal mem (a + 1) h M < 2 ^ w := by
      have positive := base_pos h
      change mem a + base h * unsignedVal mem (a + 1) h M < 2 ^ w at valueBound
      nlinarith only [valueBound, positive]
    have productBound : base h * unsignedVal mem (a + 1) h M < 2 ^ w := by
      change mem a + base h * unsignedVal mem (a + 1) h M < 2 ^ w at valueBound
      omega
    have lowWord : mem a < 2 ^ w := lt_trans lowValid baseWord
    refine runs_seq_call_le induction (vs := [a + 1, M, base h])
      (by eval_expr; simp [Expr.eval, BinOp.eval, startState, smallWords, lengthWord'])
      (by wram_words) ?_ ?_
    · exact ⟨⟨a + 1, M, rfl, by omega, tailValid, tailBound⟩,
        by simp only [List.getD_cons_zero, List.getD_cons_succ]; omega⟩
    · intro value mem' pos' post
      rcases post with ⟨sameMemory, returned⟩
      subst mem'
      change value = unsignedVal mem (a + 1) h M at returned
      have valueWord : value < 2 ^ w := by omega
      refine runs_ret_le (v := unsignedVal mem a h (M + 1))
        (by simp only [unsignedVal]; eval_expr) ?_ ?_
      · exact ⟨rfl, rfl⟩
      · simp only [packContract, Contract.below, List.getD_cons_zero, List.getD_cons_succ,
          Expr.size_bin, Expr.size_reg, Expr.size_const, Expr.size_load,
          argsSize_cons, argsSize_nil]
        omega

end BuyAtBulkTight.Solver.ExecutableFlowDecoder

#print axioms BuyAtBulkTight.Solver.ExecutableFlowDecoder.pack_meetsContract
