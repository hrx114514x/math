import Suite.PrattV14NonMergingFrontier

namespace Pratt
open scoped BigOperators

/-- Membership in an actual route supplies a rooted prefix ending at that
    label, not merely an independently chosen path to the label. -/
theorem labelledRoute_mem_prefix {α : Type*} {R : α → α → Prop}
    {a b x : α} {L : List α} (h : LabelledRoute R a b L)
    (hx : x∈L.reverse++[b]) :
    ∃ X, LabelledRoute R a x X ∧ X.reverse++[x] <+: L.reverse++[b] := by
  induction h with
  | empty =>
    simp at hx
    subst x
    exact ⟨[],LabelledRoute.empty,List.prefix_refl _⟩
  | @grow p q ls hp hedge ih =>
    have E : (p::ls).reverse++[q]=(ls.reverse++[p])++[q] := by simp
    rw [E] at hx ⊢
    obtain hx|hx := List.mem_append.mp hx
    · obtain ⟨X,hX,hpre⟩ := ih hx
      exact ⟨X,hX,hpre.trans (List.prefix_append _ _)⟩
    · have E' : x=q := List.mem_singleton.mp hx
      subst x
      exact ⟨p::ls,LabelledRoute.grow hp hedge,by rw [E]⟩

private theorem route_prefix_frontier {α : Type*}
    {A B : List α} (P : α→Bool) (h : A <+: B) (x : α)
    (hx : A.find? P=some x) : B.find? P=some x := by
  obtain ⟨tail,h⟩ := h
  rw [←h,List.find?_append,hx]
  rfl

/-- Once two true prime routes have chosen different first frontier
    ancestors, they have no common vertices after reaching those frontiers. -/
theorem pratt_distinct_frontier_tails_nonmerging (Q root : ℕ) (P : ℕ → Bool)
    (a b x f₁ f₂ : ℕ) (A B X₁ X₂ : List ℕ)
    (hX₁ : LabelledRoute (lowWindowPrimeLink Q) root x X₁)
    (hX₂ : LabelledRoute (lowWindowPrimeLink Q) root x X₂)
    (hA : X₁.reverse++[x] <+: A.reverse++[a])
    (hB : X₂.reverse++[x] <+: B.reverse++[b])
    (hF₁ : (A.reverse++[a]).find? P=some f₁)
    (hF₂ : (B.reverse++[b]).find? P=some f₂)
    (hSeen : ∃ z,(X₁.reverse++[x]).find? P=some z) :
    f₁=f₂ := by
  obtain ⟨z,hz⟩ := hSeen
  have hz' : (X₂.reverse++[x]).find? P=some z := by
    rwa [← lowWindow_prime_route_unique hX₁ hX₂]
  have H₁ := route_prefix_frontier P hA z hz
  have H₂ := route_prefix_frontier P hB z hz'
  rw [hF₁] at H₁
  rw [hF₂] at H₂
  exact (Option.some.inj H₁).trans (Option.some.inj H₂).symm

/-- In a finite tuple of paths, a packet of exactly h genuinely distinct
    postfrontier vertices per path contributes all h × k vertices to the
    union, once nonmerging has established pairwise disjointness. -/
theorem pratt_tail_vertex_count {ι : Type*} (I : Finset ι) (V : ι→Finset ℕ)
    (U : Finset ℕ) (h : ℕ) (hV : ∀ i∈I,V i⊆U)
    (hCard : ∀ i∈I,(V i).card=h)
    (hDisj : ∀ i∈I,∀ j∈I,i≠j→Disjoint (V i) (V j)) :
    h*I.card≤U.card := by
  classical
  have HD : (I.biUnion V).card=∑ i∈I,(V i).card := Finset.card_biUnion hDisj
  have HC : (∑ i∈I,(V i).card)=I.card*h := by
    rw [Finset.sum_congr rfl hCard]
    simp
  rw [mul_comm,← HC,← HD]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hV)

#print axioms labelledRoute_mem_prefix
#print axioms pratt_distinct_frontier_tails_nonmerging
#print axioms pratt_tail_vertex_count
end Pratt
