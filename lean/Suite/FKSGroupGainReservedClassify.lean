import Suite.FKSGroupGainReservedOneLeaf
import Suite.FKSGroupGainReservedStarCases
import Suite.FKSRetainBudgetClassification

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_triangle_clique_cost (edges : E → Finset V) (x : E → ℝ)
    (p q r : V) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (epq epr eqr : E)
    (H₁ : edges epq = {p,q}) (H₂ : edges epr = {p,r}) (H₃ : edges eqr = {q,r})
    (hx : Feasible edges x) (hcl : ∀ e f, (edges e ∩ edges f).Nonempty) :
    gainReservedCliqueCost edges x ≤ (1-(∑ e, edgeMass edges x e))/3 := by
  let tri : Finset V := {p,q,r}
  have htri : tri.card = 3 := by simp [tri,hpq,hpr,hqr]
  apply gain_triangle_reserved_clique_cost edges x tri htri _ hx hcl
  intro e
  have meet (f : E) (v w : V) (hf : edges f = {v,w}) : v ∈ edges e ∨ w ∈ edges e := by
    obtain ⟨i,hi⟩ := hcl e f
    have his := (Finset.mem_inter.mp hi)
    rw [hf] at his
    have he : i = v ∨ i = w := by simpa using his.2
    rcases he with rfl | rfl
    · exact Or.inl his.1
    · exact Or.inr his.1
  have enough (v w : V) (hn : v ≠ w)
      (hv : v ∈ edges e) (hw : w ∈ edges e) (hv' : v ∈ tri) (hw' : w ∈ tri) :
      2 ≤ (edges e ∩ tri).card := by
    have H : ({v,w} : Finset V) ⊆ edges e ∩ tri := by
      intro i hi
      have hh : i = v ∨ i = w := by simpa using hi
      rcases hh with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hv,hv'⟩
      · exact Finset.mem_inter.mpr ⟨hw,hw'⟩
    simpa [hn] using Finset.card_le_card H
  have pT : p ∈ tri := by simp [tri]
  have qT : q ∈ tri := by simp [tri]
  have rT : r ∈ tri := by simp [tri]
  by_cases hp : p ∈ edges e
  · rcases meet eqr q r H₃ with hq | hr
    · exact enough p q hpq hp hq pT qT
    · exact enough p r hpr hp hr pT rT
  · exact enough q r hqr ((meet epq p q H₁).resolve_left hp)
      ((meet epr p r H₂).resolve_left hp) qT rT

theorem gain_actual_reserved_clique_baseline_or_star (ed : E → Finset V) (x : E → ℝ)
    (hx : Feasible ed x) (hcl : ∀ e f, (ed e ∩ ed f).Nonempty)
    (hmin : ∀ e, 2 ≤ (ed e).card) (hInj : Function.Injective ed) :
    gainReservedCliqueCost ed x ≤ (1-(∑ e, edgeMass ed x e))/3 ∨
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
        · have H' := gain_mixed_star_two_three ed x c two high avoid leaf hx hcl hp H₂ H₃ H₄ hleaf H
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
        exact Or.inl (gain_mixed_star_one_leaf ed x c l hcl' two left right both hx hcl hp
          (fun f hf => (hsingle f hf).symm ▸ hce) (fun f hf => (Finset.mem_filter.mp hf).2)
          (fun f hf => (Finset.mem_filter.mp hf).2) (fun f hf => (Finset.mem_filter.mp hf).2))
    · exact Or.inl (gain_triangle_clique_cost ed x p q r hpq hpr hqr e g f he hg hf hx hcl)
  · apply Or.inl
    apply gain_high_reserved_clique_cost ed x hx _ hcl
    intro e
    have H := hmin e
    by_contra! HH
    have He : (ed e).card = 2 := by omega
    exact hn ⟨e,(hmem₂ e).mpr He⟩

#print axioms gain_actual_reserved_clique_baseline_or_star
end
end FKS
