import BuyAtBulkTight.Rounding.NodeWalks
import BuyAtBulkTight.Rounding.BuyingLevels

/-!
# Concrete realizations of center-path links

Every link is an actual walk in the original graph.  The same-side walk
uses two arms through one terminal; the opposite-side walk also uses the
chosen retained request path.  The residual buying and original length
functions remain separate throughout.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

variable {V C : Type*} {G : SimpleGraph V}

def sameSideLink {s x y : V} (left : G.Walk s x) (right : G.Walk s y) : G.Walk x y :=
  left.reverse.append right

theorem sameSideLink_buying (buying : V → ℝ) (hb : ∀ v, 0 ≤ buying v)
    {s x y : V} (left : G.Walk s x) (right : G.Walk s y) {a b : ℝ}
    (hl : walkCost buying left ≤ 2 * a) (hr : walkCost buying right ≤ 2 * b) :
    walkCost buying (sameSideLink left right) ≤ 2 * a + 2 * b := by
  have h := walkCost_append_le buying hb left.reverse right
  rw [walkCost_reverse] at h
  exact h.trans (add_le_add hl hr)

theorem sameSideLink_length (length : V → ℝ) (hl : ∀ v, 0 ≤ length v)
    {s x y : V} (left : G.Walk s x) (right : G.Walk s y) {U ux uy : ℝ}
    (hleft : walkCost length left ≤ U + ux) (hright : walkCost length right ≤ U + uy) :
    walkCost length (sameSideLink left right) ≤ ux + 2 * U + uy := by
  have h := walkCost_append_le length hl left.reverse right
  rw [walkCost_reverse] at h
  change walkCost length (sameSideLink left right) ≤ _ at h
  linarith

theorem sameSideLink_level_price (buying : V → ℝ) (hb : ∀ v, 0 ≤ buying v)
    {s x y : V} (left : G.Walk s x) (right : G.Walk s y)
    {base : ℝ} (hbase : 0 ≤ base) {j k : ℕ} (hjk : j < k)
    (hl : walkCost buying left ≤ 2 * buyingLevel base j)
    (hr : walkCost buying right ≤ 2 * buyingLevel base k) :
    walkCost buying (sameSideLink left right) ≤ 10 * buyingLevel base (k - 1) := by
  have h := sameSideLink_buying buying hb left right hl hr
  have hsep := buyingLevel_separation hbase hjk
  have hk : k = (k - 1) + 1 := by omega
  have hnext : buyingLevel base k = 4 * buyingLevel base (k - 1) := by
    conv_lhs => rw [hk]
    exact buyingLevel_succ base (k - 1)
  rw [hnext] at h hsep
  linarith

def acrossLink {s t x y : V} (left : G.Walk s x) (middle : G.Walk s t)
    (right : G.Walk t y) : G.Walk x y := (left.reverse.append middle).append right

theorem acrossLink_buying (buying : V → ℝ) (hb : ∀ v, 0 ≤ buying v)
    {s t x y : V} (left : G.Walk s x) (middle : G.Walk s t) (right : G.Walk t y)
    {a b c : ℝ} (hl : walkCost buying left ≤ 2 * a)
    (hm : walkCost buying middle ≤ c) (hr : walkCost buying right ≤ 2 * b) :
    walkCost buying (acrossLink left middle right) ≤ 2 * a + c + 2 * b := by
  have hfirst := walkCost_append_le buying hb left.reverse middle
  have hsecond := walkCost_append_le buying hb (left.reverse.append middle) right
  rw [walkCost_reverse] at hfirst
  change walkCost buying (acrossLink left middle right) ≤ _ at hsecond
  linarith

theorem acrossLink_length (length : V → ℝ) (hl : ∀ v, 0 ≤ length v)
    {s t x y : V} (left : G.Walk s x) (middle : G.Walk s t) (right : G.Walk t y)
    {U ux uy : ℝ} (hleft : walkCost length left ≤ U + ux)
    (hmiddle : walkCost length middle ≤ U)
    (hright : walkCost length right ≤ U + uy) :
    walkCost length (acrossLink left middle right) ≤ ux + 3 * U + uy := by
  have hfirst := walkCost_append_le length hl left.reverse middle
  have hsecond := walkCost_append_le length hl (left.reverse.append middle) right
  rw [walkCost_reverse] at hfirst
  change walkCost length (acrossLink left middle right) ≤ _ at hsecond
  linarith

theorem acrossLink_level_price (buying : V → ℝ) (hb : ∀ v, 0 ≤ buying v)
    {s t x y : V} (left : G.Walk s x) (middle : G.Walk s t) (right : G.Walk t y)
    {base : ℝ} (hbase : 0 ≤ base) {j j' k : ℕ} (hj : j ≤ k) (hj' : j' ≤ k)
    (hl : walkCost buying left ≤ 2 * buyingLevel base j)
    (hm : walkCost buying middle ≤ 4 * buyingLevel base k)
    (hr : walkCost buying right ≤ 2 * buyingLevel base j') :
    walkCost buying (acrossLink left middle right) ≤ 10 * buyingLevel base k := by
  have h := acrossLink_buying buying hb left middle right hl hm hr
  have hleft := buyingLevel_mono hbase hj
  have hright := buyingLevel_mono hbase hj'
  have hnonneg : 0 ≤ buyingLevel base k := mul_nonneg hbase (by positivity)
  linarith

/-- Distinct occurrence positions are kept even when their center labels
coincide.  `false` is the source side and `true` is the target side. -/
abbrev CenterOccurrence (k : ℕ) := Bool × Fin (k + 1)

def occurrenceCenter {k : ℕ} (sourceCenters targetCenters : Fin (k + 1) → C)
    (x : CenterOccurrence k) : C := if x.1 then targetCenters x.2 else sourceCenters x.2

def occurrencePosition {k : ℕ} (x : CenterOccurrence k) : Fin (2 * k + 2) :=
  if x.1 then ⟨2 * k + 1 - x.2.val, by omega⟩ else ⟨x.2.val, by omega⟩

theorem middle_occurrences_distinct (k : ℕ) :
    (false, (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))) ≠
      (true, (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))) := by
  intro h
  have := congrArg Prod.fst h
  contradiction

theorem occurrencePosition_injective (k : ℕ) : Function.Injective (@occurrencePosition k) := by
  intro x y h
  rcases x with ⟨sx, x⟩
  rcases y with ⟨sy, y⟩
  have hv := congrArg Fin.val h
  have hx := x.isLt
  have hy := y.isLt
  cases sx <;> cases sy <;> simp [occurrencePosition] at hv
  · congr 1
    exact Fin.ext hv
  · omega
  · omega
  · congr 1
    apply Fin.ext
    omega

end BuyAtBulkTight.Rounding
