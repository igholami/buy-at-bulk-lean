import BuyAtBulkTight.Spanner.FiniteSweep

set_option autoImplicit false

/-! # Lossless distribution of packets to indexed layer destinations -/

namespace BuyAtBulkTight.Spanner.IndexedPackets
open scoped BigOperators
universe u v w

def distribute {Index : Type u} [DecidableEq Index] {Item : Index → Type v} :
    List ((index : Index) × Item index) → (index : Index) → List (Item index)
  | [] => fun _ => []
  | ⟨index, item⟩ :: rest =>
      let grouped := distribute rest
      Function.update grouped index (item :: grouped index)

@[simp] theorem distribute_nil {Index : Type u} [DecidableEq Index] {Item : Index → Type v}
    (index : Index) : distribute ([] : List ((index : Index) × Item index)) index = [] := rfl

theorem mem_distribute {Index : Type u} [DecidableEq Index] {Item : Index → Type v}
    (items : List ((index : Index) × Item index)) (index : Index) (item : Item index) :
    item ∈ distribute items index ↔ Sigma.mk index item ∈ items := by
  induction items with
  | nil => simp [distribute]
  | cons head tail ih =>
      rcases head with ⟨other, first⟩
      by_cases same : index = other
      · subst other
        simp [distribute, ih]
      · have different : Sigma.mk index item ≠ Sigma.mk other first := by
          intro equality
          exact same (congrArg Sigma.fst equality)
        simp [distribute, Function.update_of_ne same, ih, different]

theorem total_distribute {Index : Type u} [Fintype Index] [DecidableEq Index]
    {Item : Index → Type v} {M : Type w} [AddCommMonoid M]
    (value : ∀ index, Item index → M) (items : List ((index : Index) × Item index)) :
    (∑ index, ((distribute items index).map (value index)).sum) =
      (items.map (fun item => value item.1 item.2)).sum := by
  induction items with
  | nil => simp [distribute]
  | cons head tail ih =>
      rcases head with ⟨index, item⟩
      simp only [distribute, List.map_cons, List.sum_cons]
      have updated := Finset.sum_update_of_mem (Finset.mem_univ index)
        (fun i => ((distribute tail i).map (value i)).sum)
        (((item :: distribute tail index).map (value index)).sum)
      have split := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ index)
        (fun i => ((distribute tail i).map (value i)).sum)
      simp only [← Function.apply_update
        (fun i (xs : List (Item i)) => (xs.map (value i)).sum)] at updated
      rw [updated]
      simp only [List.map_cons, List.sum_cons, add_assoc]
      rw [← split, ih]

def nonemptyFamily {Item : Type u} (head : Item) (tail : List Item) : Fin (tail.length + 1) → Item :=
  Fin.cases head (fun i => tail.get i)

theorem family_mem {Item : Type u} (head : Item) (tail : List Item) (i : Fin (tail.length + 1)) :
    nonemptyFamily head tail i ∈ head :: tail := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [nonemptyFamily]
  · exact List.mem_cons_of_mem head (List.get_mem tail j)

theorem sum_family {Item : Type u} {M : Type v} [AddCommMonoid M]
    (value : Item → M) (head : Item) (tail : List Item) :
    (∑ i, value (nonemptyFamily head tail i)) = value head + (tail.map value).sum := by
  rw [Fin.sum_univ_succ]
  simp only [nonemptyFamily, Fin.cases_zero, Fin.cases_succ]
  congr 1
  rw [← List.sum_ofFn]
  calc
    (List.ofFn (fun i => value (tail.get i))).sum =
        ((List.ofFn (fun i => tail.get i)).map value).sum := by rw [List.map_ofFn]; rfl
    _ = _ := by rw [List.ofFn_get]

end BuyAtBulkTight.Spanner.IndexedPackets
