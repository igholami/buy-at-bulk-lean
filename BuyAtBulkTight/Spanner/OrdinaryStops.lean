import BuyAtBulkTight.Spanner.TreeCandidates

set_option autoImplicit false

/-!
# Ordinary stops on a concrete tree path

The next stop is obtained from the actual walk, and its prefix has the
required bottleneck bound. If the whole suffix is unaffordable, the stop
occurs strictly before the target. Thus the plan construction decreases a
natural-number measure and strictly increases the activity at every ordinary
stop. No existence of an affordable plan is assumed here.
-/

namespace BuyAtBulkTight.Spanner
open SimpleGraph
variable {V C : Type*} {G : SimpleGraph V}

theorem walkBottleneck_le_of_prices (price : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    {s t : V} (q : G.Walk s t) (hprice : ∀ v ∈ q.support, price v ≤ a) :
    walkBottleneck price q ≤ a := by
  induction q with
  | nil => exact ha
  | @cons x y t e q ih =>
    apply max_le
    · exact (min_le_left _ _).trans (hprice x (by simp))
    · exact ih (fun v hv => hprice v (by simp [hv]))

theorem first_high_stop_exists (price : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    {s t : V} (q : G.Walk s t) (hs : price s ≤ a)
    (hlarge : a < walkBottleneck price q) :
    ∃ (z : V) (pre : G.Walk s z) (post : G.Walk z t),
      q = pre.append post ∧ a < price z ∧
      walkBottleneck price pre ≤ a ∧ 0 < pre.length ∧ 0 < post.length := by
  induction q with
  | nil => exact False.elim ((not_lt_of_ge ha) hlarge)
  | @cons x y t e q ih =>
    have htail : a < walkBottleneck price q := by
      by_contra h
      exact (not_lt_of_ge (max_le ((min_le_left _ _).trans hs)
        (le_of_not_gt h))) hlarge
    by_cases hy : a < price y
    · refine ⟨y,e.toWalk,q,rfl,hy,?_,by simp,?_⟩
      · exact max_le ((min_le_left _ _).trans hs) ha
      · cases q with
        | nil => exact False.elim ((not_lt_of_ge ha) htail)
        | cons e q => simp
    · obtain ⟨z,pre,post,hq,hz,hpre,hplen,hrlen⟩ := ih (le_of_not_gt hy) htail
      refine ⟨z,.cons e pre,post,?_,hz,?_,by simp,hrlen⟩
      · simp only [Walk.cons_append, ← hq]
      · exact max_le ((min_le_left _ _).trans hs) hpre

theorem ordinary_next_stop (price : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    {s t : V} (q : G.Walk s t) (hq : q.IsPath) (hs : price s ≤ a)
    (hlarge : a < walkBottleneck price q) :
    ∃ (z : V) (pre : G.Walk s z) (post : G.Walk z t),
      q = pre.append post ∧ a < price z ∧ walkBottleneck price pre ≤ a ∧
      z ≠ s ∧ z ≠ t ∧ post.length < q.length ∧ pre.IsPath ∧ post.IsPath := by
  obtain ⟨z,pre,post,hsplit,hz,hpre,hplen,hrlen⟩ :=
    first_high_stop_exists price a ha q hs hlarge
  have hpath : (pre.append post).IsPath := hsplit ▸ hq
  refine ⟨z,pre,post,hsplit,hz,hpre,?_,?_,?_,hpath.of_append_left,
    hpath.of_append_right⟩
  · intro he
    subst z
    exact (not_lt_of_ge hs) hz
  · intro he
    subst z
    have hn := Walk.isPath_iff_nil.mp hpath.of_append_right
    have hzero := Walk.length_eq_zero_iff.mpr hn
    omega
  · have he := congrArg Walk.length hsplit
    rw [Walk.length_append] at he
    omega

theorem ordinary_step_or_exit (price : V → ℝ) (cluster : V → C)
    (activity : C → ℝ) (ordinary : C → Prop)
    (hactivity : ∀ c, 0 ≤ activity c)
    (hlow : ∀ v, ordinary (cluster v) → price v ≤ activity (cluster v))
    {s t : V} (q : G.Walk s t) (hq : q.IsPath) (hs : ordinary (cluster s)) :
    walkBottleneck price q ≤ activity (cluster s) ∨
    ∃ (z : V) (pre : G.Walk s z) (post : G.Walk z t),
      q = pre.append post ∧ walkBottleneck price pre ≤ activity (cluster s) ∧
      activity (cluster s) < price z ∧ cluster z ≠ cluster s ∧ z ≠ t ∧
      post.length < q.length ∧ pre.IsPath ∧ post.IsPath ∧
      (ordinary (cluster z) → activity (cluster s) < activity (cluster z)) := by
  by_cases hcheap : walkBottleneck price q ≤ activity (cluster s)
  · exact Or.inl hcheap
  · obtain ⟨z,pre,post,he,hz,hpre,hne,hnt,hshort,hp,hq⟩ :=
      ordinary_next_stop price (activity (cluster s)) (hactivity _) q hq
        (hlow s hs) (lt_of_not_ge hcheap)
    refine Or.inr ⟨z,pre,post,he,hpre,hz,?_,hnt,hshort,hp,hq,?_⟩
    · intro hc
      have hzlow := hlow z (hc.symm ▸ hs)
      rw [hc] at hzlow
      exact (not_lt_of_ge hzlow) hz
    · intro ho
      exact hz.trans_le (hlow z ho)

end BuyAtBulkTight.Spanner
