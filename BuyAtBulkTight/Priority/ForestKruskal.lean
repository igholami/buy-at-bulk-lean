import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false

/-!
A finite Kruskal construction, grouped by release level. Each pass scans
all ordered vertex pairs and adds an available edge exactly when its
endpoints are not yet connected. The resulting forest preserves the
connected components at every release threshold. No spanning-forest or
connectivity-preservation premise is assumed.
-/

noncomputable section
namespace BuyAtBulkTight.Priority.Forest
open SimpleGraph

variable {V : Type*}

def edgeStep (G F : SimpleGraph V) (e : V × V) : SimpleGraph V := by
  classical
  exact if G.Adj e.1 e.2 ∧ ¬ F.Reachable e.1 e.2 then F ⊔ edge e.1 e.2 else F

theorem le_edgeStep (G F : SimpleGraph V) (e : V × V) : F ≤ edgeStep G F e := by
  classical
  unfold edgeStep
  split_ifs
  · exact le_sup_left
  · exact le_rfl

theorem edgeStep_le (G F : SimpleGraph V) (e : V × V) (sub : F ≤ G) :
    edgeStep G F e ≤ G := by
  classical
  unfold edgeStep
  split_ifs with h
  · apply sup_le sub
    intro u v adjacent
    rcases (edge_adj e.1 e.2 u v).mp adjacent with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact h.1
    · exact h.1.symm
  · exact sub

theorem edgeStep_acyclic (G F : SimpleGraph V) (e : V × V) (acyclic : F.IsAcyclic) :
    (edgeStep G F e).IsAcyclic := by
  classical
  unfold edgeStep
  split_ifs with h
  · exact acyclic.sup_edge_of_not_reachable h.2
  · exact acyclic

theorem edgeStep_reachable (G F : SimpleGraph V) (e : V × V) (available : G.Adj e.1 e.2) :
    (edgeStep G F e).Reachable e.1 e.2 := by
  classical
  by_cases connected : F.Reachable e.1 e.2
  · exact connected.mono (le_edgeStep G F e)
  · unfold edgeStep
    rw [if_pos ⟨available, connected⟩]
    apply Adj.reachable
    exact Or.inr ((edge_adj e.1 e.2 e.1 e.2).mpr ⟨Or.inl ⟨rfl, rfl⟩, available.ne⟩)

def scan (G : SimpleGraph V) : List (V × V) → SimpleGraph V → SimpleGraph V
  | [], F => F
  | e :: rest, F => scan G rest (edgeStep G F e)

theorem le_scan (G : SimpleGraph V) (es : List (V × V)) (F : SimpleGraph V) :
    F ≤ scan G es F := by
  induction es generalizing F with
  | nil => exact le_rfl
  | cons e es ih => exact (le_edgeStep G F e).trans (ih _)

theorem scan_le (G : SimpleGraph V) (es : List (V × V)) (F : SimpleGraph V) (sub : F ≤ G) :
    scan G es F ≤ G := by
  induction es generalizing F with
  | nil => exact sub
  | cons e es ih => exact ih _ (edgeStep_le G F e sub)

theorem scan_acyclic (G : SimpleGraph V) (es : List (V × V)) (F : SimpleGraph V)
    (acyclic : F.IsAcyclic) : (scan G es F).IsAcyclic := by
  induction es generalizing F with
  | nil => exact acyclic
  | cons e es ih => exact ih _ (edgeStep_acyclic G F e acyclic)

theorem scan_mem_reachable (G : SimpleGraph V) (es : List (V × V)) (F : SimpleGraph V)
    (e : V × V) (member : e ∈ es) (available : G.Adj e.1 e.2) :
    (scan G es F).Reachable e.1 e.2 := by
  induction es generalizing F with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with equal | later
    · subst first
      exact (edgeStep_reachable G F e available).mono (le_scan G rest _)
    · exact ih _ later

variable [Fintype V]

def extendForest (G F : SimpleGraph V) : SimpleGraph V := by
  classical
  exact scan G (Finset.univ : Finset (V × V)).toList F

theorem le_extendForest (G F : SimpleGraph V) : F ≤ extendForest G F := le_scan _ _ _

theorem extendForest_le (G F : SimpleGraph V) (sub : F ≤ G) : extendForest G F ≤ G :=
  scan_le _ _ _ sub

theorem extendForest_acyclic (G F : SimpleGraph V) (acyclic : F.IsAcyclic) :
    (extendForest G F).IsAcyclic := scan_acyclic _ _ _ acyclic

theorem extendForest_reachable (G F : SimpleGraph V) (sub : F ≤ G) :
    (extendForest G F).Reachable = G.Reachable := by
  classical
  funext u v
  apply propext
  constructor
  · exact Reachable.mono (extendForest_le G F sub)
  · rintro ⟨p⟩
    induction p with
    | nil => exact Reachable.rfl
    | @cons u v w adjacent rest ih =>
      have connected : (extendForest G F).Reachable u v :=
        scan_mem_reachable G _ F (u,v) (by simp) adjacent
      exact connected.trans ih

def atLevel (G : SimpleGraph V) (release : Sym2 V → ℕ) (d : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ release s(u,v) ≤ d
  symm.symm u v h := by
    exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
  loopless.irrefl u h := G.loopless.irrefl u h.1

theorem atLevel_le (G : SimpleGraph V) (release : Sym2 V → ℕ) (d : ℕ) :
    atLevel G release d ≤ G := fun _ _ h => h.1

theorem atLevel_mono (G : SimpleGraph V) (release : Sym2 V → ℕ) {a b : ℕ} (order : a ≤ b) :
    atLevel G release a ≤ atLevel G release b := fun _ _ h => ⟨h.1, h.2.trans order⟩

def stage (G : SimpleGraph V) (release : Sym2 V → ℕ) : ℕ → SimpleGraph V
  | 0 => extendForest (atLevel G release 0) ⊥
  | n+1 => extendForest (atLevel G release (n+1)) (stage G release n)

theorem stage_le (G : SimpleGraph V) (release : Sym2 V → ℕ) (n : ℕ) :
    stage G release n ≤ atLevel G release n := by
  induction n with
  | zero => exact extendForest_le _ _ bot_le
  | succ n ih => exact extendForest_le _ _ (ih.trans (atLevel_mono _ _ (Nat.le_succ n)))

theorem stage_acyclic (G : SimpleGraph V) (release : Sym2 V → ℕ) (n : ℕ) :
    (stage G release n).IsAcyclic := by
  induction n with
  | zero => exact extendForest_acyclic _ _ isAcyclic_bot
  | succ n ih => exact extendForest_acyclic _ _ ih

theorem stage_mono (G : SimpleGraph V) (release : Sym2 V → ℕ) : Monotone (stage G release) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_extendForest _ _

theorem stage_reachable (G : SimpleGraph V) (release : Sym2 V → ℕ) (n : ℕ) :
    (stage G release n).Reachable = (atLevel G release n).Reachable := by
  cases n with
  | zero => exact extendForest_reachable _ _ bot_le
  | succ n => exact extendForest_reachable _ _ ((stage_le _ _ n).trans
      (atLevel_mono _ _ (Nat.le_succ n)))

def lastLevel (release : Sym2 V → ℕ) : ℕ := by
  classical
  exact Finset.univ.sup release

theorem release_le_last (release : Sym2 V → ℕ) (e : Sym2 V) : release e ≤ lastLevel release := by
  classical
  exact Finset.le_sup (f := release) (Finset.mem_univ e)

def kruskalForest (G : SimpleGraph V) (release : Sym2 V → ℕ) : SimpleGraph V :=
  stage G release (lastLevel release)

theorem kruskalForest_le (G : SimpleGraph V) (release : Sym2 V → ℕ) :
    kruskalForest G release ≤ G := (stage_le _ _ _).trans (atLevel_le _ _ _)

theorem kruskalForest_acyclic (G : SimpleGraph V) (release : Sym2 V → ℕ) :
    (kruskalForest G release).IsAcyclic := stage_acyclic _ _ _

/-- Every release threshold has exactly the same connected components
before and after the finite edge-insertion construction. -/
theorem kruskalForest_atLevel_reachable (G : SimpleGraph V) (release : Sym2 V → ℕ) (d : ℕ) :
    (atLevel (kruskalForest G release) release d).Reachable =
      (atLevel G release d).Reachable := by
  funext u v
  apply propext
  constructor
  · exact Reachable.mono (fun _ _ h => ⟨kruskalForest_le G release h.1, h.2⟩)
  · intro connected
    let k := min d (lastLevel release)
    have equal : atLevel G release d = atLevel G release k := by
      ext x y
      constructor
      · intro h
        exact ⟨h.1, le_min h.2 (release_le_last release _)⟩
      · intro h
        exact ⟨h.1, h.2.trans (Nat.min_le_left _ _)⟩
    have earlier : (stage G release k).Reachable u v := by
      rw [stage_reachable, ← equal]
      exact connected
    apply earlier.mono
    intro x y h
    refine ⟨stage_mono G release (Nat.min_le_right _ _) h, ?_⟩
    exact (stage_le G release k h).2.trans (Nat.min_le_left _ _)

#print axioms kruskalForest_atLevel_reachable
#print axioms kruskalForest_acyclic

end BuyAtBulkTight.Priority.Forest
