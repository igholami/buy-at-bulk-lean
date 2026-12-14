import BuyAtBulkTight.Spanner.NetworkCost

/-! Actual oriented link steps and their breadth-first-layer classification. -/
set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
universe u v w

namespace SelectedLinkWalk
variable {V : Type u} {E : Type v} {links : LinkSystem V E}

/-- The relation is tested on the actual traversal orientation of every link. -/
def AllSteps (rel : V → V → Prop) : {a b : V} → SelectedLinkWalk links a b → Prop
  | _, _, .nil _ => True
  | _, _, .forward e rest => rel (links.left e) (links.right e) ∧ AllSteps rel rest
  | _, _, .backward e rest => rel (links.right e) (links.left e) ∧ AllSteps rel rest

@[simp] theorem allSteps_cast (rel : V → V → Prop) {a b a' b' : V}
    (ha : a = a') (hb : b = b') (walk : SelectedLinkWalk links a b) :
    (walk.cast ha hb).AllSteps rel ↔ walk.AllSteps rel := by
  subst a'
  subst b'
  rfl

theorem allSteps_append {rel : V → V → Prop} {a b c : V}
    {p : SelectedLinkWalk links a b} {q : SelectedLinkWalk links b c}
    (hp : p.AllSteps rel) (hq : q.AllSteps rel) : (p.append q).AllSteps rel := by
  induction p with
  | nil _ => exact hq
  | forward e p ih => exact ⟨hp.1, ih hp.2 hq⟩
  | backward e p ih => exact ⟨hp.1, ih hp.2 hq⟩

theorem allSteps_mono {rel rel' : V → V → Prop} {a b : V}
    {p : SelectedLinkWalk links a b} (hp : p.AllSteps rel)
    (imp : ∀ a b, rel a b → rel' a b) : p.AllSteps rel' := by
  induction p with
  | nil _ => trivial
  | forward e p ih => exact ⟨imp _ _ hp.1, ih hp.2⟩
  | backward e p ih => exact ⟨imp _ _ hp.1, ih hp.2⟩

theorem allSteps_of_used {rel : V → V → Prop} {a b : V}
    (p : SelectedLinkWalk links a b)
    (symmetric : ∀ x y, rel x y → rel y x)
    (good : ∀ e ∈ p.used, rel (links.left e) (links.right e)) : p.AllSteps rel := by
  induction p with
  | nil _ => trivial
  | forward e p ih =>
      exact ⟨good e (by simp [used]),
        ih (fun f member => good f (by simp [used, member]))⟩
  | backward e p ih =>
      exact ⟨symmetric _ _ (good e (by simp [used])),
        ih (fun f member => good f (by simp [used, member]))⟩

/-- Every traversed selected link is a literal graph edge when the selected
link endpoints are distinct. This retains the selected link ID as its edge
witness, including when the route traverses the link backwards. -/
theorem allSteps_selectedGraph (selected : Finset E) {a b : V}
    (p : SelectedLinkWalk links a b) (supported : p.UsesOnly selected)
    (nonloop : ∀ e ∈ selected, links.left e ≠ links.right e) :
    p.AllSteps (links.selectedGraph selected).Adj := by
  apply p.allSteps_of_used (fun _ _ edge => edge.symm)
  intro e member
  exact ⟨nonloop e (supported e member), Or.inl ⟨e, supported e member, rfl, rfl⟩⟩

theorem allSteps_reverse {rel : V → V → Prop} {a b : V}
    {p : SelectedLinkWalk links a b} (hp : p.AllSteps rel)
    (symmetric : ∀ a b, rel a b → rel b a) : p.reverse.AllSteps rel := by
  induction p with
  | nil _ => trivial
  | forward e p ih =>
      exact allSteps_append (ih hp.2) ⟨symmetric _ _ hp.1, trivial⟩
  | backward e p ih =>
      exact allSteps_append (ih hp.2) ⟨symmetric _ _ hp.1, trivial⟩

abbrev Flat (height : V → ℕ) {a b : V} (p : SelectedLinkWalk links a b) : Prop :=
  p.AllSteps (fun x y => height x = height y)

/-- Every step stays in its current layer or advances exactly one layer
toward the root. This condition is directional, including backward links. -/
abbrev Descending (height : V → ℕ) {a b : V} (p : SelectedLinkWalk links a b) : Prop :=
  p.AllSteps (fun x y => height x = height y ∨ height x = height y + 1)

theorem flat_descending {height : V → ℕ} {a b : V}
    {p : SelectedLinkWalk links a b} (hp : p.Flat height) : p.Descending height :=
  allSteps_mono hp (fun _ _ h => Or.inl h)

theorem flat_reverse {height : V → ℕ} {a b : V}
    {p : SelectedLinkWalk links a b} (hp : p.Flat height) : p.reverse.Flat height :=
  allSteps_reverse hp (fun _ _ h => h.symm)

def exitPrice (height : V → ℕ) (e : E) : ℝ :=
  if height (links.left e) = height (links.right e) then 0 else 1

def otherPrice (height : V → ℕ) (e : E) : ℝ :=
  if height (links.left e) = height (links.right e) then 1 else 0

/-- Count every actual traversed link whose two endpoint layers differ. -/
def exitCount (height : V → ℕ) : {a b : V} → SelectedLinkWalk links a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .forward e rest =>
      (if height (links.left e) = height (links.right e) then 0 else 1) + exitCount height rest
  | _, _, .backward e rest =>
      (if height (links.left e) = height (links.right e) then 0 else 1) + exitCount height rest

/-- Count every actual traversed link whose endpoint layers are equal. -/
def otherCount (height : V → ℕ) : {a b : V} → SelectedLinkWalk links a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .forward e rest =>
      (if height (links.left e) = height (links.right e) then 1 else 0) + otherCount height rest
  | _, _, .backward e rest =>
      (if height (links.left e) = height (links.right e) then 1 else 0) + otherCount height rest

theorem exitCount_cast {a b : V} (p : SelectedLinkWalk links a b) (height : V → ℕ) :
    (p.exitCount height : ℝ) = p.cost (exitPrice (links := links) height) := by
  induction p with
  | nil _ => simp [exitCount, cost]
  | forward e p ih =>
      simp only [exitCount, cost, Nat.cast_add, ih, exitPrice]
      split_ifs <;> norm_num
  | backward e p ih =>
      simp only [exitCount, cost, Nat.cast_add, ih, exitPrice]
      split_ifs <;> norm_num

theorem otherCount_cast {a b : V} (p : SelectedLinkWalk links a b) (height : V → ℕ) :
    (p.otherCount height : ℝ) = p.cost (otherPrice (links := links) height) := by
  induction p with
  | nil _ => simp [otherCount, cost]
  | forward e p ih =>
      simp only [otherCount, cost, Nat.cast_add, ih, otherPrice]
      split_ifs <;> norm_num
  | backward e p ih =>
      simp only [otherCount, cost, Nat.cast_add, ih, otherPrice]
      split_ifs <;> norm_num

theorem classifiedCount_eq_length {a b : V} (p : SelectedLinkWalk links a b) (height : V → ℕ) :
    p.exitCount height + p.otherCount height = p.length := by
  induction p with
  | nil _ => rfl
  | forward e p ih =>
      simp only [exitCount, otherCount, length]
      split_ifs <;> omega
  | backward e p ih =>
      simp only [exitCount, otherCount, length]
      split_ifs <;> omega

end SelectedLinkWalk

namespace PacketRouting
variable {V : Type u} {E : Type v} {links : LinkSystem V E} {threshold : ℝ}

/-- Ordinary meetings use only same-layer arrival links. Boundary meetings
use walks that descend through the breadth-first layers. -/
def Layered (height : V → ℕ) :
    {T : MergeTree} → {origin : V} → PacketRouting links threshold T origin → Prop
  | _, _, .leaf _ _ _ => True
  | _, _, .restart _ _ _ children arrivals _ _ =>
      (∀ i, Layered height (children i)) ∧ (∀ i, (arrivals i).Flat height)
  | _, _, .retain _ _ _ children arrivals _ _ =>
      (∀ i, Layered height (children i)) ∧ (∀ i, (arrivals i).Flat height)
  | _, _, .boundary _ _ _ children arrivals _ =>
      (∀ i, Layered height (children i)) ∧ (∀ i, (arrivals i).Descending height)

@[simp] theorem layered_castOrigin {T : MergeTree} {origin other : V}
    (equal : origin = other) (routing : PacketRouting links threshold T origin) (height : V → ℕ) :
    (routing.castOrigin equal).Layered height ↔ routing.Layered height := by
  subst other
  rfl

theorem toWalk_descending {T : MergeTree} {origin : V}
    (routing : PacketRouting links threshold T origin) (height : V → ℕ)
    (layered : routing.Layered height) (terminal : T.Leaf) :
    (routing.toWalk terminal).Descending height := by
  induction routing with
  | leaf vertex initialMass positive => trivial
  | restart trees origins current children arrivals short guard ih =>
      rcases terminal with ⟨i, terminal⟩
      exact SelectedLinkWalk.allSteps_append (ih i (layered.1 i) terminal)
        (SelectedLinkWalk.flat_descending (layered.2 i))
  | retain trees origins current children arrivals short guard ih =>
      rcases terminal with ⟨i, terminal⟩
      by_cases winner : i = packetWinner trees
      · subst i
        simpa [toWalk, source] using ih (packetWinner trees) (layered.1 (packetWinner trees)) terminal
      · have good := SelectedLinkWalk.allSteps_append
          (SelectedLinkWalk.allSteps_append (ih i (layered.1 i) terminal)
            (SelectedLinkWalk.flat_descending (layered.2 i)))
          (SelectedLinkWalk.flat_descending (SelectedLinkWalk.flat_reverse (layered.2 (packetWinner trees))))
        simpa [toWalk, source, winner] using good
  | boundary trees origins current children arrivals short ih =>
      rcases terminal with ⟨i, terminal⟩
      exact SelectedLinkWalk.allSteps_append (ih i (layered.1 i) terminal) (layered.2 i)

end PacketRouting

namespace RoutedPacket
variable {V : Type u} {E : Type v} {L : Type w} {links : LinkSystem V E} {threshold : ℝ}

theorem mergeOrdinary_layered {n : ℕ} {current : V}
    (incoming : Fin (n + 1) → PacketArrival links threshold L 1 current) (height : V → ℕ)
    (children : ∀ i, (incoming i).packet.routing.Layered height)
    (arrivals : ∀ i, (incoming i).arrival.Flat height) :
    (mergeOrdinary incoming).routing.Layered height := by
  classical
  by_cases restart : packetRestart threshold (arrivalTrees incoming)
  · simpa [mergeOrdinary, ordinaryRouting, restart, PacketRouting.Layered] using And.intro children arrivals
  · simpa [mergeOrdinary, ordinaryRouting, restart, PacketRouting.Layered] using And.intro children arrivals

theorem mergeBoundary_layered {n : ℕ} {current : V}
    (incoming : Fin (n + 1) → PacketArrival links threshold L 2 current) (height : V → ℕ)
    (children : ∀ i, (incoming i).packet.routing.Layered height)
    (arrivals : ∀ i, (incoming i).arrival.Descending height) :
    (mergeBoundary incoming).routing.Layered height := ⟨children, arrivals⟩

end RoutedPacket
end BuyAtBulkTight.Spanner
