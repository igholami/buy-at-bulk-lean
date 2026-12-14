import BuyAtBulkTight.Tradeoff.Meeting
import BuyAtBulkTight.Spanner.IndexedPackets
import Mathlib.Data.Fintype.EquivFin

/-! Actual packet mergers for every survivor of a finite meeting. The
subfamilies partition the input, so every token is preserved exactly. -/
noncomputable section
namespace BuyAtBulkTight.Tradeoff
open BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v w

def enumerate {ι : Type*} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty) :
    Fin (S.card - 1 + 1) ≃ {i // i ∈ S} := by
  apply (Fintype.equivFinOfCardEq _).symm
  rw [Fintype.card_coe]
  exact (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm

theorem sum_enumerate {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (S : Finset ι) (hS : S.Nonempty) (value : ι → M) :
    (∑ i, value (enumerate S hS i).val) = ∑ i ∈ S, value i := by
  have he := Fintype.sum_equiv (enumerate S hS)
    (fun i => value (enumerate S hS i).val) (fun i => value i.val) (fun _ => rfl)
  exact he.trans (Finset.sum_coe_sort S value)

variable {Vertex : Type u} {Link : Type v} {Label : Type w}
    {links : LinkSystem Vertex Link} {n : ℕ} {plans : LayerPlans links n}
    {g : ℝ} {cluster : Fin n}

def mergeSet {ι : Type*} [DecidableEq ι]
    (incoming : ι → PlannedArrival links plans g Label cluster)
    (S : Finset ι) (hS : S.Nonempty) : PacketOnPlan links plans g Label cluster :=
  PlannedArrival.merge (fun i => incoming (enumerate S hS i).val)

theorem mergeSet_tokens {ι : Type*} [DecidableEq ι]
    (incoming : ι → PlannedArrival links plans g Label cluster)
    (S : Finset ι) (hS : S.Nonempty) :
    (mergeSet incoming S hS).packet.tokens = ∑ i ∈ S, (incoming i).packet.tokens :=
  (PlannedArrival.merge_tokens _).trans (sum_enumerate S hS (fun i => (incoming i).packet.tokens))

theorem mergeSet_usesOnly {ι : Type*} [DecidableEq ι]
    (incoming : ι → PlannedArrival links plans g Label cluster)
    (S : Finset ι) (hS : S.Nonempty) (selected : Finset Link)
    (hs : ∀ i ∈ S, (incoming i).UsesOnly selected) :
    (mergeSet incoming S hS).packet.UsesOnly selected :=
  PlannedArrival.merge_usesOnly _ selected (fun i => hs _ (enumerate S hS i).property)

def meetFamily {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hg : 1 < g) (incoming : ι → PlannedArrival links plans g Label cluster) :
    List (PacketOnPlan links plans g Label cluster) :=
  let mass := fun i => (incoming i).packet.tree.mass
  (survivors g mass).attach.toList.map (fun j =>
    mergeSet incoming (assigned g mass j.val) ⟨j.val, assigned_self g mass j.val j.property⟩)

theorem meetFamily_length {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hg : 1 < g) (incoming : ι → PlannedArrival links plans g Label cluster) :
    ((meetFamily hg incoming).length : ℝ) < g ^ 2 := by
  simp only [meetFamily, List.length_map, Finset.length_toList, Finset.card_attach]
  exact survivors_card_lt g hg _ (fun i => (incoming i).packet.mass_pos)

theorem meetFamily_tokens {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hg : 1 < g) (incoming : ι → PlannedArrival links plans g Label cluster) :
    ((meetFamily hg incoming).map (fun packet => packet.packet.tokens)).sum =
      ∑ i, (incoming i).packet.tokens := by
  classical
  unfold meetFamily
  simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
  calc
    _ = ∑ j ∈ (survivors g (fun i => (incoming i).packet.tree.mass)).attach,
        ∑ i ∈ assigned g (fun i => (incoming i).packet.tree.mass) j.val, (incoming i).packet.tokens := by
      apply Finset.sum_congr rfl
      intro j _
      exact mergeSet_tokens incoming _ _
    _ = ∑ j ∈ survivors g (fun i => (incoming i).packet.tree.mass),
        ∑ i ∈ assigned g (fun i => (incoming i).packet.tree.mass) j, (incoming i).packet.tokens :=
      Finset.sum_attach (survivors g (fun i => (incoming i).packet.tree.mass))
        (fun j => ∑ i ∈ assigned g (fun i => (incoming i).packet.tree.mass) j, (incoming i).packet.tokens)
    _ = _ := assigned_sum g hg _ (fun i => (incoming i).packet.mass_pos) _

theorem meetFamily_usesOnly {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hg : 1 < g) (incoming : ι → PlannedArrival links plans g Label cluster)
    (selected : Finset Link) (hs : ∀ i, (incoming i).UsesOnly selected) :
    ∀ packet ∈ meetFamily hg incoming, packet.packet.UsesOnly selected := by
  intro packet hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact mergeSet_usesOnly incoming _ _ selected (fun i _ => hs i)

def meet (hg : 1 < g) :
    List (PlannedArrival links plans g Label cluster) → List (PacketOnPlan links plans g Label cluster)
  | [] => []
  | head :: tail => meetFamily hg (IndexedPackets.nonemptyFamily head tail)

theorem meet_length (hg : 1 < g) (incoming : List (PlannedArrival links plans g Label cluster)) :
    ((meet hg incoming).length : ℝ) ≤ g ^ 2 := by
  cases incoming with
  | nil => simp [meet]; positivity
  | cons head tail => exact (meetFamily_length hg _).le

theorem meet_tokens (hg : 1 < g) (incoming : List (PlannedArrival links plans g Label cluster)) :
    ((meet hg incoming).map (fun packet => packet.packet.tokens)).sum =
      (incoming.map (fun packet => packet.packet.tokens)).sum := by
  cases incoming with
  | nil => simp [meet]
  | cons head tail =>
      exact (meetFamily_tokens hg _).trans (by
        simpa using IndexedPackets.sum_family (fun packet => packet.packet.tokens) head tail)

theorem meet_usesOnly (hg : 1 < g) (incoming : List (PlannedArrival links plans g Label cluster))
    (selected : Finset Link) (hs : ∀ packet ∈ incoming, packet.UsesOnly selected) :
    ∀ packet ∈ meet hg incoming, packet.packet.UsesOnly selected := by
  cases incoming with
  | nil => simp [meet]
  | cons head tail =>
      exact meetFamily_usesOnly hg _ selected
        (fun i => hs _ (IndexedPackets.family_mem head tail i))

end BuyAtBulkTight.Tradeoff
