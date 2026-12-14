import Suite.FKSPseudoforest

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def componentLinks (edges : E → Finset V) (s t : Finset E) : Finset (E × E) :=
  (s.product t).filter (fun ef => (edges ef.1 ∩ edges ef.2).Nonempty)

/-- Distinct links of two matchings double-count distinct ground points.
This is the actual finite sets inequality used in the two-sided six-leaf
exception of Section 8. -/
theorem linked_matching_ground_limit (edges : E → Finset V) (s t : Finset E)
    (hs : Matching edges s) (ht : Matching edges t) :
    ((s.biUnion edges) ∪ (t.biUnion edges)).card + (componentLinks edges s t).card ≤
      (∑ e ∈ s, (edges e).card)+(∑ e ∈ t, (edges e).card) := by
  classical
  let links := componentLinks edges s t
  let U := s.biUnion edges
  let W := t.biUnion edges
  have overlap (p : E × E) (hp : p ∈ links) : (edges p.1 ∩ edges p.2).Nonempty :=
    (Finset.mem_filter.mp hp).2
  have hU : U.card = ∑ e ∈ s, (edges e).card := Finset.card_biUnion (fun e he f hf hne => hs e he f hf hne)
  have hW : W.card = ∑ e ∈ t, (edges e).card := Finset.card_biUnion (fun e he f hf hne => ht e he f hf hne)
  have hL : links.card ≤ (U ∩ W).card := by
    by_cases H : links.Nonempty
    · obtain ⟨p,hp⟩ := H
      let pick (z : E × E) : V := if hz : z ∈ links then (overlap z hz).choose else (overlap p hp).choose
      have hmem (z : E × E) (hz : z ∈ links) : pick z ∈ edges z.1 ∩ edges z.2 := by
        simp only [pick,dif_pos hz]
        exact (overlap z hz).choose_spec
      have hsides (z : E × E) (hz : z ∈ links) : z.1 ∈ s ∧ z.2 ∈ t :=
        Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      have hInj : Set.InjOn pick (links : Set (E × E)) := by
        intro a ha b hb h
        have haa := Finset.mem_inter.mp (hmem a ha)
        have hbb := Finset.mem_inter.mp (hmem b hb)
        have H1 : a.1 = b.1 := by
          by_contra hn
          exact Finset.disjoint_left.mp (hs a.1 (hsides a ha).1 b.1 (hsides b hb).1 hn)
            haa.1 (h.symm ▸ hbb.1)
        have H2 : a.2 = b.2 := by
          by_contra hn
          exact Finset.disjoint_left.mp (ht a.2 (hsides a ha).2 b.2 (hsides b hb).2 hn)
            haa.2 (h.symm ▸ hbb.2)
        exact Prod.ext H1 H2
      have hsub : links.image pick ⊆ U ∩ W := by
        intro v hv
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨h1,h2⟩ := Finset.mem_inter.mp (hmem z hz)
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨z.1,(hsides z hz).1,h1⟩,
           Finset.mem_biUnion.mpr ⟨z.2,(hsides z hz).2,h2⟩⟩
      simpa only [Finset.card_image_of_injOn hInj] using Finset.card_le_card hsub
    · have h₀ : links = ∅ := Finset.not_nonempty_iff_eq_empty.mp H
      simp [h₀]
  change (U ∪ W).card + links.card ≤ _
  rw [← hU,← hW,← Finset.card_union_add_card_inter]
  omega

/-- At most one independent two-edge can belong to two stars of distinct
centers. Therefore two six-leaf stars cannot fit into nine ground points.
This formalizes the original exceptional count, separately from proving
that activated clients and centers all belong to the stated union. -/
theorem two_six_leaf_stars_not_on_nine (edges : E → Finset V) (a b : Finset E)
    (c d : V) (used : Finset V)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (hcd : c ≠ d) (ha : 6 ≤ a.card) (hb : 6 ≤ b.card) (hused : used.card ≤ 9)
    (hc : ∀ e ∈ a, (edges e).card = 2 ∧ c ∈ edges e)
    (hd : ∀ e ∈ b, (edges e).card = 2 ∧ d ∈ edges e)
    (hs : ∀ e ∈ a ∪ b, edges e ⊆ used) : False := by
  have hh (e : E) (he : e ∈ a ∩ b) : edges e = {c,d} := by
    obtain ⟨he₁,he₂⟩ := Finset.mem_inter.mp he
    have H : ({c,d} : Finset V) ⊆ edges e := by
      intro z hz
      have hz' : z = c ∨ z = d := by simpa using hz
      rcases hz' with rfl | rfl
      · exact (hc e he₁).2
      · exact (hd e he₂).2
    exact (Finset.eq_of_subset_of_card_le H (by simp [(hc e he₁).1,hcd])).symm
  have hI : (a ∩ b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    apply hli.injective
    funext z
    change incidence edges z e = incidence edges z f
    simp [incidence,hh e he,hh f hf]
  have hsub : ((a ∪ b).biUnion edges) ⊆ used := by
    intro v hv
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    exact hs e he hve
  have hN := (independent_incidence_support_card edges (a ∪ b) hli).trans (Finset.card_le_card hsub)
  have hcard := Finset.card_union_add_card_inter a b
  omega

#print axioms linked_matching_ground_limit
#print axioms two_six_leaf_stars_not_on_nine
end
end FKS
