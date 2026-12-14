import BuyAtBulkTight.Execution.PhysicalAssemblyWords
import BuyAtBulkTight.Rounding.Height

/-!
# Substitution of the paper's actual logarithmic number of buying levels

These bounds use `roundingLevels h = (ceil(log₂(2h)) - 1)/2`, rather than
assuming a logarithmic level count for an arbitrary instance. Each request has
an actual retained path, so the supplied positive-flow path-occurrence size
already bounds `h`. The resulting near-linear bounds concern the complete
physical constructor; the rounding producer and reporting composition remain
separate until their executed callers are connected.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner
open BuyAtBulkTight.Execution.PhysicalForest

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i)

include ret in
theorem request_count_le_originalInputSize : h ≤ originalInputSize lp := by
  classical
  let chosen : Fin h → InputPath lp ret := fun i => ⟨i, ⟨(ret i).chosen, (ret i).chosen_mem⟩⟩
  have hinj : Function.Injective chosen := by
    intro i j hij
    exact congrArg Sigma.fst hij
  have hc := Fintype.card_le_of_injective chosen hinj
  simp only [Fintype.card_fin] at hc
  exact hc.trans ((inputPath_count_le_size lp ret).trans (retainedInputSize_le_original lp ret))

def sourceLog (lp : FinitePathLP G (Fin h) P) : Nat := Nat.clog 2 (2 * originalInputSize lp) + 1

include ret in
theorem paperLevels_le_sourceLog : roundingLevels h ≤ sourceLog lp := by
  have hcount := request_count_le_originalInputSize lp ret
  have hlog := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hcount)
  unfold roundingLevels roundingHeight sourceLog
  omega

include ret in
theorem paperLevels_sq_le_sourceLog : (roundingLevels h) ^ 2 ≤ (sourceLog lp) ^ 2 :=
  Nat.pow_le_pow_left (paperLevels_le_sourceLog lp ret) 2

include ret in
theorem paperLevels_le_sourceLog_sq : roundingLevels h ≤ (sourceLog lp) ^ 2 := by
  have hl := paperLevels_le_sourceLog lp ret
  have hp : 1 ≤ sourceLog lp := by unfold sourceLog; omega
  nlinarith

variable (base : ℝ) (bought : Finset V)
    (covered : CoversScans lp ret base (roundingLevels h) bought)
    (hbase : 0 ≤ base)
    (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base (roundingLevels h))

theorem paperAssemblyInput_vertices_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base (roundingLevels h) bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link → Nat)
    (buffers : AssemblyInput (ChosenCenter lp ret base (roundingLevels h))
      (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link) :
    let input := actualAssemblyInput lp ret base (roundingLevels h) bought covered hbase htop recipes selected encode left right buffers
    privateVertexCount input.centers + middleVertexCount input.middles ≤
      16 * originalInputSize lp * (sourceLog lp) ^ 2 := by
  have hb := actualAssemblyInput_vertices_le lp ret base (roundingLevels h) bought covered hbase htop
    recipes selected hsimple encode left right buffers
  have hlin := Nat.mul_le_mul_right (originalInputSize lp) (paperLevels_le_sourceLog_sq lp ret)
  have hsq := Nat.mul_le_mul_right (originalInputSize lp) (paperLevels_sq_le_sourceLog lp ret)
  dsimp only at hb ⊢
  nlinarith

theorem paperAssemblyInput_cost_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base (roundingLevels h) bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link → Nat)
    (buffers : AssemblyInput (ChosenCenter lp ret base (roundingLevels h))
      (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link) :
    assemblyCost (actualAssemblyInput lp ret base (roundingLevels h) bought covered hbase htop recipes selected encode left right buffers) ≤
      11400 * originalInputSize lp * (sourceLog lp) ^ 2 + 400 := by
  have hb := actualAssemblyInput_cost_le lp ret base (roundingLevels h) bought covered hbase htop
    recipes selected hsimple encode left right buffers
  have hlin := Nat.mul_le_mul_right (originalInputSize lp) (paperLevels_le_sourceLog_sq lp ret)
  have hsq := Nat.mul_le_mul_right (originalInputSize lp) (paperLevels_sq_le_sourceLog lp ret)
  calc
    _ ≤ 2400 * roundingLevels h * originalInputSize lp +
        9000 * (roundingLevels h) ^ 2 * originalInputSize lp + 400 := hb
    _ = 2400 * (roundingLevels h * originalInputSize lp) +
        9000 * ((roundingLevels h) ^ 2 * originalInputSize lp) + 400 := by ring
    _ ≤ 2400 * ((sourceLog lp) ^ 2 * originalInputSize lp) +
        9000 * ((sourceLog lp) ^ 2 * originalInputSize lp) + 400 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hlin) (Nat.mul_le_mul_left _ hsq)) _
    _ = _ := by ring

theorem paperAssemblyInput_cells_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base (roundingLevels h) bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link → Nat)
    (buffers : AssemblyInput (ChosenCenter lp ret base (roundingLevels h))
      (generatedPrefixTreeFamily lp ret base (roundingLevels h) bought covered hbase htop).Link) :
    assemblyCellCount (actualAssemblyInput lp ret base (roundingLevels h) bought covered hbase htop recipes selected encode left right buffers) ≤
      215 * originalInputSize lp * (sourceLog lp) ^ 2 := by
  have hb := actualAssemblyInput_cells_le lp ret base (roundingLevels h) bought covered hbase htop
    recipes selected hsimple encode left right buffers
  have hlin := Nat.mul_le_mul_right (originalInputSize lp) (paperLevels_le_sourceLog_sq lp ret)
  have hsq := Nat.mul_le_mul_right (originalInputSize lp) (paperLevels_sq_le_sourceLog lp ret)
  have hlog : 1 ≤ (sourceLog lp) ^ 2 := by
    have hp : 0 < sourceLog lp := by unfold sourceLog; omega
    exact Nat.succ_le_of_lt (pow_pos hp _)
  have hbase := Nat.mul_le_mul_right (originalInputSize lp) hlog
  calc
    _ ≤ originalInputSize lp + 22 * roundingLevels h * originalInputSize lp +
        192 * (roundingLevels h) ^ 2 * originalInputSize lp := hb
    _ = originalInputSize lp + 22 * (roundingLevels h * originalInputSize lp) +
        192 * ((roundingLevels h) ^ 2 * originalInputSize lp) := by ring
    _ ≤ (sourceLog lp) ^ 2 * originalInputSize lp + 22 * ((sourceLog lp) ^ 2 * originalInputSize lp) +
        192 * ((sourceLog lp) ^ 2 * originalInputSize lp) :=
      Nat.add_le_add (Nat.add_le_add (by simpa using hbase) (Nat.mul_le_mul_left _ hlin)) (Nat.mul_le_mul_left _ hsq)
    _ = _ := by ring

end BuyAtBulkTight.Execution.CenterPrefix
