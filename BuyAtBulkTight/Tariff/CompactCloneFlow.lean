import BuyAtBulkTight.Tariff.CloneGraph
import BuyAtBulk.Model.CompactFlowReverse

/-! Direct compact-flow construction on the clone graph. Each cloned
transport entry is one original entry times the two endpoint proportions.
This representation has polynomially many coordinates and does not enumerate
the Cartesian product of copy assignments to whole original paths. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.CompactCloning
open BuyAtBulk
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} {h : ℕ}
variable {J : V → Type} [∀ v, Fintype (J v)]
variable (f : CompactFlow.Solution G h) (anchor : ∀ v, J v)
variable (q : Fin h → (v : V) → J v → ℚ)

def node (i : Fin h) (a : Sigma J) : ℚ := q i a.1 a.2 * f.node i a.1
def transport (i : Fin h) (a b : Sigma J) : ℚ :=
  q i a.1 a.2 * q i b.1 b.2 * f.transport i a.1 b.1

variable (unit : ∀ i v, ∑ j, q i v j = 1)
include unit

theorem incoming_sum (i : Fin h) (b : Sigma J) :
    (∑ a, transport f q i a b) = q i b.1 b.2 * ∑ u, f.transport i u b.1 := by
  calc
    _ = ∑ u, ∑ j, q i u j * (q i b.1 b.2 * f.transport i u b.1) := by
      simp only [transport, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ u, (∑ j, q i u j) * (q i b.1 b.2 * f.transport i u b.1) := by
      simp only [Finset.sum_mul]
    _ = ∑ u, q i b.1 b.2 * f.transport i u b.1 := by simp only [unit, one_mul]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem outgoing_sum (i : Fin h) (a : Sigma J) :
    (∑ b, transport f q i a b) = q i a.1 a.2 * ∑ v, f.transport i a.1 v := by
  calc
    _ = ∑ v, ∑ j, q i v j * (q i a.1 a.2 * f.transport i a.1 v) := by
      simp only [transport, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ v, (∑ j, q i v j) * (q i a.1 a.2 * f.transport i a.1 v) := by
      simp only [Finset.sum_mul]
    _ = ∑ v, q i a.1 a.2 * f.transport i a.1 v := by simp only [unit, one_mul]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem terminal_proportion (i : Fin h) (v : V) (singleton : Subsingleton (J v)) (j : J v) :
    q i v j = 1 := by
  have total := unit i v
  have sum : (∑ k, q i v k) = q i v j := by
    apply Finset.sum_eq_single j
    · intro k _ unequal
      exact (unequal (singleton.elim k j)).elim
    · intro absent
      exact (absent (Finset.mem_univ j)).elim
  rwa [sum] at total

theorem terminal_indicator (i : Fin h) (v : V) (singleton : Subsingleton (J v)) (a : Sigma J) :
    q i a.1 a.2 * (if v = a.1 then 1 else 0) =
      if Sigma.mk v (anchor v) = a then 1 else 0 := by
  rcases a with ⟨u, j⟩
  by_cases same : v = u
  · subst u
    have copies : anchor v = j := singleton.elim _ _
    simp [copies, terminal_proportion q unit i v singleton j]
  · have different : Sigma.mk v (anchor v) ≠ Sigma.mk u j :=
      fun equal => same (congrArg Sigma.fst equal)
    simp [same, different]

omit unit

variable (q_nonneg : ∀ i v j, 0 ≤ q i v j)
variable (opening : Sigma J → ℚ) (opening_bounds : ∀ a, 0 ≤ opening a ∧ opening a ≤ 1)
variable (capacity : ∀ i a, q i a.1 a.2 * f.node i a.1 ≤ opening a)
variable (source_singleton : ∀ i, Subsingleton (J (f.source i)))
variable (target_singleton : ∀ i, Subsingleton (J (f.target i)))

/-- The feasibility construction is independent of all tariffs. Prices are
initially zero; repricing below supplies the actual objective while retaining
all compact coordinates. -/
def solution : CompactFlow.Solution (cloneGraph G J) h where
  source i := ⟨f.source i, anchor (f.source i)⟩
  target i := ⟨f.target i, anchor (f.target i)⟩
  buying := fun _ => 0
  physical := fun _ => 0
  demand := f.demand
  opening := opening
  node := node f q
  transport := transport f q
  buying_nonneg := fun _ => le_rfl
  physical_nonneg := fun _ => le_rfl
  demand_pos := f.demand_pos
  opening_bounds := opening_bounds
  node_nonneg i a := mul_nonneg (q_nonneg i a.1 a.2) (f.node_nonneg i a.1)
  transport_nonneg i a b := mul_nonneg
    (mul_nonneg (q_nonneg i a.1 a.2) (q_nonneg i b.1 b.2)) (f.transport_nonneg i a.1 b.1)
  transport_nonedge i a b nonedge := by
    unfold transport
    rw [f.transport_nonedge i a.1 b.1 nonedge, mul_zero]
  capacity := capacity
  incoming_balance i a := by
    rw [incoming_sum f q unit]
    unfold node
    rw [← mul_sub, f.incoming_balance]
    have identity := terminal_indicator anchor q unit i (f.source i) (source_singleton i) a
    by_cases same : Sigma.mk (f.source i) (anchor (f.source i)) = a <;>
      simpa only [same, ↓reduceIte] using identity
  outgoing_balance i a := by
    rw [outgoing_sum f q unit]
    unfold node
    rw [← mul_sub, f.outgoing_balance, mul_neg]
    have identity := congrArg Neg.neg
      (terminal_indicator anchor q unit i (f.target i) (target_singleton i) a)
    by_cases same : Sigma.mk (f.target i) (anchor (f.target i)) = a <;>
      simpa only [same, ↓reduceIte] using identity
  source_buying := fun _ => rfl
  source_physical := fun _ => rfl
  target_buying := fun _ => rfl
  target_physical := fun _ => rfl

/-- Assign any nonnegative prices which vanish at the private endpoints.
All flow, opening and demand coordinates remain literally the same. -/
def reprice (S : CompactFlow.Solution (cloneGraph G J) h)
    (buying physical : Sigma J → ℚ)
    (buying_nonneg : ∀ a, 0 ≤ buying a) (physical_nonneg : ∀ a, 0 ≤ physical a)
    (source_buying : ∀ i, buying (S.source i) = 0)
    (source_physical : ∀ i, physical (S.source i) = 0)
    (target_buying : ∀ i, buying (S.target i) = 0)
    (target_physical : ∀ i, physical (S.target i) = 0) : CompactFlow.Solution (cloneGraph G J) h :=
  { S with
    buying := buying
    physical := physical
    buying_nonneg := buying_nonneg
    physical_nonneg := physical_nonneg
    source_buying := source_buying
    source_physical := source_physical
    target_buying := target_buying
    target_physical := target_physical }

theorem clone_vertex_count : Fintype.card (Sigma J) = ∑ v, Fintype.card (J v) :=
  Fintype.card_sigma

theorem clone_variable_count : Fintype.card (CompactFlow.VariableIndex (Sigma J) h) =
    (∑ v, Fintype.card (J v)) + h *
      ((∑ v, Fintype.card (J v)) + (∑ v, Fintype.card (J v)) ^ 2) := by
  rw [CompactFlow.variable_count, Fintype.card_sigma]

end BuyAtBulkTight.Tariff.CompactCloning

#print axioms BuyAtBulkTight.Tariff.CompactCloning.solution
