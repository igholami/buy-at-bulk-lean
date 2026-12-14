import BuyAtBulkTight.Execution.CenterMiddlePaths

/-!
# The actual request family has only `O(A J²)` copied middle occurrences

Every link retains its own request index and its two occurrence positions. The
generated top level is strictly below `J`, so that request has at most `(2J)²`
ordered link IDs. Each copied middle uses at most three pieces of that request's
retained input paths. The bound is derived for those actual indexed walks and any
selected subset, with no assumed bound on a separately supplied descriptor count.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)

def originalRequest (index : Fin (Fintype.card (IndirectRequest lp ret base))) : Fin h :=
  ((Fintype.equivFin (IndirectRequest lp ret base)).symm index).val

theorem originalRequest_injective : Function.Injective (originalRequest lp ret base) := by
  intro i j he
  apply (Fintype.equivFin (IndirectRequest lp ret base)).symm.injective
  exact Subtype.ext he

theorem indexed_request_sizes_le_original :
    (∑ index, requestInputSize lp ret (originalRequest lp ret base index)) ≤ originalInputSize lp := by
  have hs : (∑ index, requestInputSize lp ret (originalRequest lp ret base index)) ≤
      ∑ i : Fin h, requestInputSize lp ret i :=
    Finset.sum_le_sum_of_injOn (originalRequest lp ret base)
      (originalRequest_injective lp ret base).injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  rw [requestInputSize_sum] at hs
  exact hs.trans (retainedInputSize_le_original lp ret)

variable (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J)

def indexedPrefixArmSplits (index : Fin (Fintype.card (IndirectRequest lp ret base))) :
    RequestArmSplits (indexedPrefixRequestData lp ret base J bought covered hbase htop index) := by
  let i := (Fintype.equivFin (IndirectRequest lp ret base)).symm index
  let k := chooseLastActive lp ret base J htop i
  exact generatedRequestArmSplits lp ret base J bought covered hbase i.val k.index
    k.below_top k.active k.next_reaches

theorem indexed_middle_support_le (index : Fin (Fintype.card (IndirectRequest lp ret base)))
    {x y : CenterOccurrence (indexedPrefixRequestData lp ret base J bought covered hbase htop index).top}
    (recipe : OccurrenceRecipe (indexedPrefixRequestData lp ret base J bought covered hbase htop index) x y) :
    (recipe.middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop index)).support.length ≤
      3 * requestInputSize lp ret (originalRequest lp ret base index) := by
  let i := (Fintype.equivFin (IndirectRequest lp ret base)).symm index
  let k := chooseLastActive lp ret base J htop i
  exact generated_middle_support_le lp ret base J bought covered hbase i.val k.index
    k.below_top k.active k.next_reaches recipe

theorem generated_occCount_le (index : Fin (Fintype.card (IndirectRequest lp ret base))) :
    (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).occCount index ≤ 2 * J := by
  let i := (Fintype.equivFin (IndirectRequest lp ret base)).symm index
  let k := chooseLastActive lp ret base J htop i
  change 2 * k.index + 2 ≤ 2 * J
  have hk := k.below_top
  omega

abbrev PrefixLinkRecipe
    (e : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :=
  OccurrenceRecipe (indexedPrefixRequestData lp ret base J bought covered hbase htop e.1)
    (positionOccurrence e.2.1) (positionOccurrence e.2.2)

theorem selected_middle_copies_le_original
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :
    (∑ e ∈ selected,
      ((recipes e).middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.length) ≤
      12 * J ^ 2 * originalInputSize lp := by
  let F := generatedPrefixTreeFamily lp ret base J bought covered hbase htop
  have hper : ∀ e : F.Link,
      ((recipes e).middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.length ≤
        3 * requestInputSize lp ret (originalRequest lp ret base e.1) :=
    fun e => indexed_middle_support_le lp ret base J bought covered hbase htop e.1 (recipes e)
  calc
    _ ≤ ∑ e : F.Link, 3 * requestInputSize lp ret (originalRequest lp ret base e.1) := by
      exact (Finset.sum_le_sum (fun e _ => hper e)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))
    _ = ∑ index : Fin F.count,
        F.occCount index * F.occCount index *
          (3 * requestInputSize lp ret (originalRequest lp ret base index)) := by
      change (∑ e : (index : Fin F.count) × (Fin (F.occCount index) × Fin (F.occCount index)),
        3 * requestInputSize lp ret (originalRequest lp ret base e.1)) = _
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Nat.nsmul_eq_mul]
    _ ≤ ∑ index : Fin F.count,
        12 * J ^ 2 * requestInputSize lp ret (originalRequest lp ret base index) := by
      apply Finset.sum_le_sum
      intro index _
      have hc := generated_occCount_le lp ret base J bought covered hbase htop index
      have hs : F.occCount index * F.occCount index ≤ (2 * J) * (2 * J) := Nat.mul_self_le_mul_self hc
      calc
        _ ≤ (2 * J) * (2 * J) *
            (3 * requestInputSize lp ret (originalRequest lp ret base index)) := Nat.mul_le_mul_right _ hs
        _ = _ := by ring
    _ = 12 * J ^ 2 * ∑ index, requestInputSize lp ret (originalRequest lp ret base index) := by
      rw [Finset.mul_sum]
      rfl
    _ ≤ 12 * J ^ 2 * originalInputSize lp :=
      Nat.mul_le_mul_left _ (indexed_request_sizes_le_original lp ret base)

theorem selected_middle_piece_count
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :
    (∑ e ∈ selected,
      ((recipes e).middlePieces (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).length) ≤
      3 * selected.card := by
  calc
    _ ≤ ∑ _e ∈ selected, 3 := Finset.sum_le_sum (fun e _ =>
      (recipes e).middlePieces_count (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1))
    _ = _ := by simp [Nat.mul_comm]

end BuyAtBulkTight.Execution.CenterPrefix
