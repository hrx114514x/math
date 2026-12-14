import Suite.FKSHigh

namespace FKS
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private theorem twice_edge_at (s : Finset V) (c : V) (hs : s.card = 2) (hc : c ∈ s) :
    ∃ l, c ≠ l ∧ s = {c,l} := by
  obtain ⟨a,b,hab,hs'⟩ := Finset.card_eq_two.mp hs
  have hh : c = a ∨ c = b := by simpa [hs'] using hc
  rcases hh with rfl | rfl
  · exact ⟨b,hab,hs'⟩
  · refine ⟨a,hab.symm,?_⟩
    rw [hs']
    ext t
    simp [or_comm]

/-- The triangle-versus-star dichotomy at the start of Section 5.
Parallel indices do not affect the structural conclusion. -/
theorem two_edge_clique_dichotomy (edges : E → Finset V) (two : Finset E)
    (hn : two.Nonempty) (ht : ∀ e ∈ two, (edges e).card = 2)
    (hcl : ∀ e ∈ two, ∀ f ∈ two, (edges e ∩ edges f).Nonempty) :
    (∃ c, ∀ e ∈ two, c ∈ edges e) ∨
    ∃ p q r : V, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ∃ e ∈ two, ∃ f ∈ two, ∃ g ∈ two,
        edges e = {p,q} ∧ edges f = {q,r} ∧ edges g = {p,r} := by
  classical
  by_cases h : ∃ c, ∀ e ∈ two, c ∈ edges e
  · exact Or.inl h
  have avoid (v : V) : ∃ e ∈ two, v ∉ edges e := by
    by_contra! hh
    exact h ⟨v,hh⟩
  obtain ⟨e,he⟩ := hn
  obtain ⟨p,q,hpq,he'⟩ := Finset.card_eq_two.mp (ht e he)
  obtain ⟨f,hf,hfp⟩ := avoid p
  have cover (a b : E) (ha : a ∈ two) (hb : b ∈ two)
      (u v : V) (ha' : edges a = {u,v}) (hn : u ∉ edges b) : v ∈ edges b := by
    obtain ⟨w,hw⟩ := hcl a ha b hb
    obtain ⟨hw₁,hw₂⟩ := Finset.mem_inter.mp hw
    have hh : w = u ∨ w = v := by simpa [ha'] using hw₁
    rcases hh with rfl | rfl
    · exact (hn hw₂).elim
    · exact hw₂
  have hfq := cover e f he hf p q he' hfp
  obtain ⟨r,hqr,hf'⟩ := twice_edge_at (edges f) q (ht f hf) hfq
  have hpr : p ≠ r := fun H => hfp (by rw [hf',H]; simp)
  obtain ⟨g,hg,hgq⟩ := avoid q
  have he'' : edges e = {q,p} := by rw [he']; ext v; simp [or_comm]
  have hgp := cover e g he hg q p he'' hgq
  have hgr := cover f g hf hg q r hf' hgq
  have hsub : ({p,r} : Finset V) ⊆ edges g := by
    intro v hv
    have H : v = p ∨ v = r := by simpa using hv
    rcases H with rfl | rfl
    · exact hgp
    · exact hgr
  have hg' : edges g = {p,r} := (Finset.eq_of_subset_of_card_le hsub (by simp [ht g hg,hpr])).symm
  exact Or.inr ⟨p,q,r,hpq,hpr,hqr,e,he,f,hf,g,hg,he',hf',hg'⟩

/-- Unique leaves on a simple star, with a bona fide edge representation. -/
theorem two_edge_star_labels (edges : E → Finset V) (two : Finset E) (c : V)
    (ht : ∀ e ∈ two, (edges e).card = 2 ∧ c ∈ edges e)
    (hinj : Set.InjOn edges (two : Set E)) :
    ∃ leaf : E → V, Set.InjOn leaf (two : Set E) ∧
      ∀ e ∈ two, leaf e ≠ c ∧ ({c, leaf e} : Finset V) = edges e := by
  classical
  let leaf (e : E) : V := if he : e ∈ two then
    (twice_edge_at (edges e) c (ht e he).1 (ht e he).2).choose else c
  have H (e : E) (he : e ∈ two) : leaf e ≠ c ∧ ({c, leaf e} : Finset V) = edges e := by
    dsimp only [leaf]
    rw [dif_pos he]
    obtain ⟨h1,h2⟩ := (twice_edge_at (edges e) c (ht e he).1 (ht e he).2).choose_spec
    exact ⟨h1.symm,h2.symm⟩
  refine ⟨leaf,?_,H⟩
  intro e he f hf hz
  apply hinj he hf
  rw [← (H e he).2,← (H f hf).2,hz]

#print axioms two_edge_clique_dichotomy
#print axioms two_edge_star_labels
end
end FKS
