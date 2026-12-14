import BuyAtBulkTight.Tariff.CompactMenuLP

/-! The compact finite-menu matrix has entries in {-1,0,1}, independently
of demands and option prices. Its right-hand side has the same alphabet. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.CompactMenu
open BuyAtBulk
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {h : ℕ} {A : V → Type} [∀ v, Fintype (A v)]

def basis (c : VariableIndex h A) : Coordinate h A := Pi.single c 1

private theorem opening_sum_basis (v : V) (c : VariableIndex h A) :
    (∑ a, openingMap h A v a (basis c)) =
      match c with
      | .inl ⟨w, _⟩ => if v = w then 1 else 0
      | _ => 0 := by
  classical
  rcases c with ⟨w, b⟩ | ⟨j, w, b⟩ | ⟨j, w⟩ | ⟨j, u, w⟩
  · by_cases same : v = w
    · subst w
      simp [openingMap, basis, Pi.single_apply]
    · simp [openingMap, basis, Pi.single_apply, same, Ne.symm same]
  all_goals simp [openingMap, basis, Pi.single_apply]

private theorem usage_sum_basis (i : Fin h) (v : V) (c : VariableIndex h A) :
    (∑ a, usageMap h A i v a (basis c)) =
      match c with
      | .inr (.inl (j, ⟨w, _⟩)) => if i = j ∧ v = w then 1 else 0
      | _ => 0 := by
  classical
  rcases c with ⟨w, b⟩ | ⟨j, w, b⟩ | ⟨j, w⟩ | ⟨j, u, w⟩
  · simp [usageMap, basis, Pi.single_apply]
  · by_cases si : i = j <;> by_cases sv : v = w
    · subst j; subst w
      simp [usageMap, basis, Pi.single_apply]
    · simp [usageMap, basis, Pi.single_apply, sv, Ne.symm sv]
    · simp [usageMap, basis, Pi.single_apply, si, Ne.symm si]
    · simp [usageMap, basis, Pi.single_apply, si, Ne.symm si]
  all_goals simp [usageMap, basis, Pi.single_apply]

private theorem transport_sum_basis (incoming : Bool) (i : Fin h) (v : V)
    (c : VariableIndex h A) :
    (if incoming then ∑ u, transportMap h A i u v (basis c)
      else ∑ u, transportMap h A i v u (basis c)) =
      match c with
      | .inr (.inr (.inr (j, u, w))) =>
        if i = j ∧ (if incoming then v = w else v = u) then 1 else 0
      | _ => 0 := by
  classical
  have singleton_card (a : V) : (Finset.univ.filter fun x => a = x).card = 1 := by
    have singleton : (Finset.univ.filter fun x => a = x) = {a} := by
      ext x
      simp [eq_comm]
    rw [singleton]
    exact Finset.card_singleton a
  cases incoming <;>
    rcases c with ⟨w, b⟩ | ⟨j, w, b⟩ | ⟨j, w⟩ | ⟨j, u, w⟩ <;>
    simp [transportMap, basis, Pi.single_apply, eq_comm, and_assoc, and_left_comm]
  all_goals by_cases hi : i = j
  all_goals by_cases hvu : v = u
  all_goals by_cases hvw : v = w
  all_goals simp_all [singleton_card]

def SmallCoefficient (q : ℚ) : Prop := q = -1 ∨ q = 0 ∨ q = 1

private theorem small_indicator (p : Prop) [Decidable p] :
    SmallCoefficient (if p then 1 else 0) := by
  by_cases hp : p <;> simp [SmallCoefficient, hp]

private theorem small_neg {q : ℚ} (small : SmallCoefficient q) : SmallCoefficient (-q) := by
  rcases small with rfl | rfl | rfl <;> norm_num [SmallCoefficient]

private theorem node_basis (i : Fin h) (v : V) (c : VariableIndex h A) :
    nodeMap h A i v (basis c) =
      match c with
      | .inr (.inr (.inl (j, w))) => if i = j ∧ v = w then 1 else 0
      | _ => 0 := by
  classical
  rcases c with ⟨w, b⟩ | ⟨j, w, b⟩ | ⟨j, w⟩ | ⟨j, u, w⟩ <;>
    simp [nodeMap, basis, Pi.single_apply, eq_comm, and_comm]

private theorem small_throughput (i : Fin h) (v : V) (c : VariableIndex h A) :
    SmallCoefficient (throughputMap h A i v (basis c)) := by
  simp only [throughputMap, LinearMap.sub_apply, LinearMap.sum_apply,
    usage_sum_basis, node_basis]
  rcases c with ⟨w, b⟩ | ⟨j, w, b⟩ | ⟨j, w⟩ | ⟨j, u, w⟩
  · simp [SmallCoefficient]
  · simpa using small_indicator (i = j ∧ v = w)
  · simpa using small_neg (small_indicator (i = j ∧ v = w))
  · simp [SmallCoefficient]

private theorem small_balance (incoming : Bool) (i : Fin h) (v : V)
    (c : VariableIndex h A) : SmallCoefficient (balanceMap h A incoming i v (basis c)) := by
  have sums := transport_sum_basis incoming i v c
  cases incoming <;>
    simp only [balanceMap, Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply,
      LinearMap.sum_apply, node_basis] at sums ⊢
  all_goals rw [sums]
  all_goals rcases c with ⟨w, b⟩ | ⟨j, w, b⟩ | ⟨j, w⟩ | ⟨j, u, w⟩
  all_goals simp only [zero_sub, sub_zero]
  all_goals first
    | exact small_indicator _
    | exact small_neg (small_indicator _)
    | norm_num [SmallCoefficient]

variable {G : SimpleGraph V} (D : Data G h)
    (buying rental : (v : V) → A v → ℚ)

theorem matrix_small (row : ConstraintIndex h A) (c : VariableIndex h A) :
    SmallCoefficient ((linearProblem D A buying rental).row row (basis c)) := by
  classical
  rcases row with ⟨upper, d⟩ | ⟨i, v, a⟩ | ⟨positive, i, v⟩ |
    ⟨⟨positive, incoming⟩, i, v⟩ | ⟨i, u, v⟩ | v
  · cases upper <;>
      simp only [linearProblem, Bool.false_eq_true, ↓reduceIte,
        LinearMap.neg_apply, LinearMap.proj_apply, basis, Pi.single_apply]
    all_goals split_ifs <;> norm_num [SmallCoefficient]
  · rcases c with ⟨w, b⟩ | ⟨j, w, b⟩ | ⟨j, w⟩ | ⟨j, u, w⟩ <;>
      simp only [linearProblem, LinearMap.sub_apply, usageMap, openingMap,
        LinearMap.proj_apply, basis, Pi.single_apply]
    all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, zero_sub, sub_zero]
    · exact small_neg (small_indicator _)
    · exact small_indicator _
    · simp [SmallCoefficient]
    · simp [SmallCoefficient]
  · cases positive <;>
      simp only [linearProblem, Bool.false_eq_true, ↓reduceIte,
        LinearMap.smul_apply, smul_eq_mul, one_mul, neg_one_mul]
    · exact small_neg (small_throughput i v c)
    · exact small_throughput i v c
  · cases positive <;>
      simp only [linearProblem, Bool.false_eq_true, ↓reduceIte,
        LinearMap.smul_apply, smul_eq_mul, one_mul, neg_one_mul]
    · exact small_neg (small_balance incoming i v c)
    · exact small_balance incoming i v c
  · by_cases edge : G.Adj u v
    · simp [linearProblem, edge, SmallCoefficient]
    · simp only [linearProblem, edge, ↓reduceIte, transportMap,
        LinearMap.proj_apply, basis, Pi.single_apply]
      split_ifs <;> norm_num [SmallCoefficient]
  · simp only [linearProblem, LinearMap.sum_apply, opening_sum_basis]
    rcases c with ⟨w, b⟩ | ⟨j, w, b⟩ | ⟨j, w⟩ | ⟨j, u, w⟩
    · exact small_indicator _
    all_goals simp [SmallCoefficient]

theorem bound_small (row : ConstraintIndex h A) :
    SmallCoefficient ((linearProblem D A buying rental).bound row) := by
  rcases row with ⟨upper, d⟩ | ⟨i, v, a⟩ | ⟨positive, i, v⟩ |
    ⟨⟨positive, incoming⟩, i, v⟩ | ⟨i, u, v⟩ | v
  all_goals simp only [linearProblem, balanceBound]
  all_goals try split_ifs
  all_goals norm_num [SmallCoefficient]

end BuyAtBulkTight.Tariff.CompactMenu

#print axioms BuyAtBulkTight.Tariff.CompactMenu.matrix_small
#print axioms BuyAtBulkTight.Tariff.CompactMenu.bound_small
