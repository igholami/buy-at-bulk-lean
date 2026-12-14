import BuyAtBulkTight.Spanner.SelectedLinkWalk
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
# Local inputs to one ordinary-cluster sweep

The ordinary clusters are indexed in increasing activity. Each plan starts
at its owner, visits strictly increasing ordinary indices, and ends at an
exit stop. A possible exceptional exit contributes a preselected walk of at
most one link after that stop. For every origin/current pair on the plan,
the input specifies the concrete affordable shortcut ID, with its actual
cluster endpoints. The sweep will select only one such shortcut per cluster.
-/

namespace BuyAtBulkTight.Spanner
universe u v

structure LayerPlans {Vertex : Type u} {Link : Type v}
    (links : LinkSystem Vertex Link) (n : ℕ) where
  node : Fin n → Vertex
  length : Fin n → ℕ
  step : (plan : Fin n) → Fin (length plan + 1) → Fin n
  increasing : ∀ plan, StrictMono (step plan)
  first : ∀ plan, step plan 0 = plan
  exitStop : Fin n → Vertex
  exitTarget : Fin n → Vertex
  exitWalk : ∀ plan, SelectedLinkWalk links (exitStop plan) (exitTarget plan)
  exit_short : ∀ plan, (exitWalk plan).length ≤ 1
  preselected : Finset Link
  exit_supported : ∀ plan, (exitWalk plan).UsesOnly preselected
  price : Link → ℝ
  price_nonneg : ∀ link, 0 ≤ price link
  activity : Fin n → ℝ
  activity_nonneg : ∀ cluster, 0 ≤ activity cluster
  shortcut : (plan : Fin n) → (origin current : Fin (length plan + 1)) → origin ≤ current → Link
  shortcut_left : ∀ plan origin current before,
    links.left (shortcut plan origin current before) = node (step plan origin)
  shortcut_right : ∀ plan origin current before,
    links.right (shortcut plan origin current before) =
      if next : current.val + 1 < length plan + 1
      then node (step plan ⟨current.val + 1, next⟩) else exitStop plan
  shortcut_affordable : ∀ plan origin current before,
    price (shortcut plan origin current before) ≤ activity (step plan current)

namespace LayerPlans
variable {Vertex : Type u} {Link : Type v} {links : LinkSystem Vertex Link} {n : ℕ}
  (plans : LayerPlans links n)

def nextVertex (plan : Fin n) (current : Fin (plans.length plan + 1)) : Vertex :=
  if next : current.val + 1 < plans.length plan + 1
  then plans.node (plans.step plan ⟨current.val + 1, next⟩) else plans.exitStop plan

theorem current_lt_next (plan : Fin n) (current : Fin (plans.length plan + 1))
    (next : current.val + 1 < plans.length plan + 1) :
    plans.step plan current < plans.step plan ⟨current.val + 1, next⟩ :=
  plans.increasing plan (show current < ⟨current.val + 1, next⟩ from Nat.lt_succ_self _)

theorem owner_le_step (plan : Fin n) (current : Fin (plans.length plan + 1)) :
    plan ≤ plans.step plan current := by
  simpa only [plans.first] using (plans.increasing plan).monotone (Fin.zero_le current)

def shortcutWalk (plan : Fin n) (origin current : Fin (plans.length plan + 1))
    (before : origin ≤ current) :
    SelectedLinkWalk links (plans.node (plans.step plan origin)) (plans.nextVertex plan current) :=
  (SelectedLinkWalk.forward (plans.shortcut plan origin current before) (.nil _)).cast
    (plans.shortcut_left plan origin current before) (plans.shortcut_right plan origin current before)

@[simp] theorem shortcutWalk_length (plan : Fin n) (origin current : Fin (plans.length plan + 1))
    (before : origin ≤ current) : (plans.shortcutWalk plan origin current before).length = 1 := by
  simp [shortcutWalk, nextVertex, SelectedLinkWalk.length]

@[simp] theorem shortcutWalk_used (plan : Fin n) (origin current : Fin (plans.length plan + 1))
    (before : origin ≤ current) :
    (plans.shortcutWalk plan origin current before).used = [plans.shortcut plan origin current before] := by
  simp [shortcutWalk, nextVertex, SelectedLinkWalk.used]

theorem shortcutWalk_supported (plan : Fin n) (origin current : Fin (plans.length plan + 1))
    (before : origin ≤ current) (selected : Finset Link)
    (bought : plans.shortcut plan origin current before ∈ selected) :
    (plans.shortcutWalk plan origin current before).UsesOnly selected := by
  intro link member
  have equality : link = plans.shortcut plan origin current before := by simpa using member
  simpa [equality] using bought

end LayerPlans
end BuyAtBulkTight.Spanner
