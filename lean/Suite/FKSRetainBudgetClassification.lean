import Suite.FKSTwoEdgeStructure
import Suite.FKSStarOneLeafComplete
import Suite.FKSStarTwoThree

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual large star data, obtained by filtering the original clique's
edges rather than assuming a decomposition. -/
structure ActualStarPartition (ed : E → Finset V) where
  center : V
  two : Finset E
  large : Finset E
  avoid : Finset E
  leaf : E → V
  partition : two ∪ large ∪ avoid = Finset.univ
  two_form : ∀ e ∈ two, (ed e).card = 2 ∧ ({center,leaf e} : Finset V) = ed e
  high_center : ∀ e ∈ large, 3 ≤ (ed e).card ∧ center ∈ ed e
  high_avoid : ∀ e ∈ avoid, 3 ≤ (ed e).card ∧ center ∉ ed e
  leaf_inj : Set.InjOn leaf (two : Set E)
  large_enough : 4 ≤ two.card

theorem actual_clique_baseline_or_star (ed : E → Finset V) (x : E → ℝ)
    (hx : Feasible ed x) (hcl : ∀ e f, (ed e ∩ ed f).Nonempty)
    (hmin : ∀ e, 2 ≤ (ed e).card) (hInj : Function.Injective ed) :
    cliqueCost ed x ≤ (1-(∑ e, edgeMass ed x e))/3 ∨
      Nonempty (ActualStarPartition ed) := by
  classical
  let two := Finset.univ.filter (fun e => (ed e).card = 2)
  have hmem₂ (e : E) : e ∈ two ↔ (ed e).card = 2 := by simp [two]
  by_cases hn : two.Nonempty
  · rcases two_edge_clique_dichotomy ed two hn (fun e he => (hmem₂ e).mp he)
      (fun e _ f _ => hcl e f) with ⟨c,hc⟩ | ⟨p,q,r,hpq,hpr,hqr,e,_,f,_,g,_,he,hf,hg⟩
    · obtain ⟨leaf,hleaf,hform⟩ := two_edge_star_labels ed two c
        (fun e he => ⟨(hmem₂ e).mp he,hc e he⟩) (fun _ _ _ _ hh => hInj hh)
      by_cases H : 2 ≤ two.card
      · let high := Finset.univ.filter (fun e => 3 ≤ (ed e).card ∧ c ∈ ed e)
        let avoid := Finset.univ.filter (fun e => 3 ≤ (ed e).card ∧ c ∉ ed e)
        have hp : two ∪ high ∪ avoid = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro e
          have hm := hmin e
          by_cases HH : (ed e).card = 2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hmem₂ e).mpr HH))
          · have Hr : 3 ≤ (ed e).card := by omega
            by_cases HHmem : c ∈ ed e
            · apply Finset.mem_union_left
              apply Finset.mem_union_right
              simp [high,Hr,HHmem]
            · apply Finset.mem_union_right
              simp [avoid,Hr,HHmem]
        have H₂ (e : E) (he : e ∈ two) :
            (ed e).card = 2 ∧ ({c,leaf e} : Finset V) = ed e :=
          ⟨(hmem₂ e).mp he,(hform e he).2⟩
        have H₃ (e : E) (he : e ∈ high) : 3 ≤ (ed e).card ∧ c ∈ ed e :=
          (Finset.mem_filter.mp he).2
        have H₄ (e : E) (he : e ∈ avoid) : 3 ≤ (ed e).card ∧ c ∉ ed e :=
          (Finset.mem_filter.mp he).2
        by_cases Hbig : 4 ≤ two.card
        · exact Or.inr ⟨⟨c,two,high,avoid,leaf,hp,H₂,H₃,H₄,hleaf,Hbig⟩⟩
        · have H' := mixed_star_two_three ed x c two high avoid leaf hx hcl hp H₂ H₃ H₄ hleaf H
            (by omega)
          exact Or.inl (H'.trans (by linarith))
      · obtain ⟨e,he⟩ := hn
        have hsingle : ∀ f ∈ two, f = e := by
          intro f hf
          by_cases Hne : f = e
          · exact Hne
          · exfalso
            have Hsub : ({f,e} : Finset E) ⊆ two := by
              intro g hg
              rcases (by simpa using hg : g = f ∨ g = e) with rfl | rfl
              · exact hf
              · exact he
            have K := Finset.card_le_card Hsub
            exact H (by simpa [Hne] using K)
        let l := leaf e
        have hce : ed e = {c,l} := (hform e he).2.symm
        have hcl' : c ≠ l := (hform e he).1.symm
        let left := Finset.univ.filter (fun f => 3 ≤ (ed f).card ∧ c ∈ ed f ∧ l ∉ ed f)
        let right := Finset.univ.filter (fun f => 3 ≤ (ed f).card ∧ c ∉ ed f ∧ l ∈ ed f)
        let both := Finset.univ.filter (fun f => 3 ≤ (ed f).card ∧ c ∈ ed f ∧ l ∈ ed f)
        have meet (f : E) : c ∈ ed f ∨ l ∈ ed f := by
          obtain ⟨v,hv⟩ := hcl e f
          obtain ⟨Ha,Hb⟩ := Finset.mem_inter.mp hv
          rw [hce] at Ha
          rcases (by simpa using Ha : v = c ∨ v = l) with rfl | rfl
          · exact Or.inl Hb
          · exact Or.inr Hb
        have hp : two ∪ left ∪ right ∪ both = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro f
          have hm := hmin f
          by_cases HH : (ed f).card = 2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              ((hmem₂ f).mpr HH)))
          · have Hr : 3 ≤ (ed f).card := by omega
            by_cases HC : c ∈ ed f <;> by_cases HL : l ∈ ed f
            · apply Finset.mem_union_right
              simp [both,Hr,HC,HL]
            · apply Finset.mem_union_left
              apply Finset.mem_union_left
              apply Finset.mem_union_right
              simp [left,Hr,HC,HL]
            · apply Finset.mem_union_left
              apply Finset.mem_union_right
              simp [right,Hr,HC,HL]
            · exact ((meet f).elim HC HL).elim
        exact Or.inl (mixed_star_one_leaf ed x c l hcl' two left right both hx hcl hp
          (fun f hf => (hsingle f hf).symm ▸ hce) (fun f hf => (Finset.mem_filter.mp hf).2)
          (fun f hf => (Finset.mem_filter.mp hf).2) (fun f hf => (Finset.mem_filter.mp hf).2))
    · exact Or.inl (triangle_clique_cost ed x p q r hpq hpr hqr e g f he hg hf hx hcl)
  · apply Or.inl
    apply high_clique_cost ed x hx _ hcl
    intro e
    have H := hmin e
    by_contra! HH
    have He : (ed e).card = 2 := by omega
    exact hn ⟨e,(hmem₂ e).mpr He⟩

#print axioms actual_clique_baseline_or_star
end
end FKS
