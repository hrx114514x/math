import Suite.FKSSamplingPathPriceTests

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1350000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_component_right_has_left_neighbor (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (g : E)
    (hG : g∈rightMatchingComponent ed a b C) (hLeft : (leftMatchingComponent ed a b C).Nonempty) :
    ∃ j∈leftMatchingComponent ed a b C,(ed j∩ed g).Nonempty := by
  classical
  obtain ⟨hf,hfC⟩ := (mem_rightMatchingComponent ed a b C g).mp hG
  obtain ⟨j,hj⟩ := hLeft
  obtain ⟨hjA,hjC⟩ := (mem_leftMatchingComponent ed a b C j).mp hj
  let R : ↥a ⊕ ↥b := .inr ⟨g,hf⟩
  let L : ↥a ⊕ ↥b := .inl ⟨j,hjA⟩
  by_contra! HF
  have hR (q : ↥a ⊕ ↥b) : ¬matchingLinkAdj ed a b R q := by
    cases q with
    | inr q => exact not_false
    | inl q =>
      intro hq
      have hm : q.val∈leftMatchingComponent ed a b C :=
        (mem_leftMatchingComponent ed a b C q.val).mpr ⟨q.property,(Quot.sound hq).symm.trans hfC⟩
      exact HF q.val hm hq
  let test : MatchingLinkComponent ed a b→Prop :=
    Quot.lift (fun q=>q=R) (by
      intro x y H
      apply propext
      constructor
      · intro HX
        exact False.elim (hR y (HX ▸ H))
      · intro HY
        exact False.elim (hR x (HY ▸ matchingLinkAdj_symmetric ed a b H)))
  have hE := congrArg test (hfC.trans hjC.symm)
  change (R=R)=(L=R) at hE
  exact Sum.noConfusion (Eq.mp hE (rfl : R=R))

/-- If a replacement has exactly the old alternating five-edge arc on
its old side, the sole new edge meeting v₀ can join only v₆: v₁ is absent
and each of v₂ through v₅ is occupied by one of two known incoming
labels. This is literal point incidence, not an assumed path ordering. -/
theorem sampled_closing_edge_is_actual_far_end (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (v : Fin 7→V) (hv : Function.Injective v)
    (e₂ e₃ e₄ e₅ e₆ g : E)
    (h₂ : ed e₂={v 1,v 2}) (h₃ : ed e₃={v 2,v 3}) (h₄ : ed e₄={v 3,v 4})
    (h₅ : ed e₅={v 4,v 5}) (h₆ : ed e₆={v 5,v 6})
    (hL : leftMatchingComponent ed a b C={e₂,e₄,e₆})
    (hG : g∈rightMatchingComponent ed a b C) (hR : (ed g).card=2)
    (hg₀ : v 0∈ed g) (hg₁ : v 1∉ed g)
    (he₃ : e₃∈b) (he₅ : e₅∈b) (hb : Matching ed b) : ed g={v 0,v 6} := by
  classical
  have hgb : g∈b := (matchingComponent_closures ed a b C).2.1 hG
  have hD₃ : g≠e₃ := by
    intro H
    have h := hg₀
    rw [H,h₃,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with H|H <;> have F := hv H <;> omega
  have hD₅ : g≠e₅ := by
    intro H
    have h := hg₀
    rw [H,h₅,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with H|H <;> have F := hv H <;> omega
  have hA : (leftMatchingComponent ed a b C).Nonempty := by rw [hL]; simp
  obtain ⟨j,hj,HM⟩ := sampling_component_right_has_left_neighbor ed a b C g hG hA
  obtain ⟨z,hz⟩ := HM
  obtain ⟨hZ,hZG⟩ := Finset.mem_inter.mp hz
  have h₂N : v 2∉ed g := fun H=>Finset.disjoint_left.mp (hb g hgb e₃ he₃ hD₃) H (by simp [h₃])
  have h₃N : v 3∉ed g := fun H=>Finset.disjoint_left.mp (hb g hgb e₃ he₃ hD₃) H (by simp [h₃])
  have h₄N : v 4∉ed g := fun H=>Finset.disjoint_left.mp (hb g hgb e₅ he₅ hD₅) H (by simp [h₅])
  have h₅N : v 5∉ed g := fun H=>Finset.disjoint_left.mp (hb g hgb e₅ he₅ hD₅) H (by simp [h₅])
  have hSix : v 6∈ed g := by
    rw [hL,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · rw [h₂,Finset.mem_insert,Finset.mem_singleton] at hZ
      exact False.elim (hZ.elim (fun H=>hg₁ (H ▸ hZG)) (fun H=>h₂N (H ▸ hZG)))
    · rw [h₄,Finset.mem_insert,Finset.mem_singleton] at hZ
      exact False.elim (hZ.elim (fun H=>h₃N (H ▸ hZG)) (fun H=>h₄N (H ▸ hZG)))
    · rw [h₆,Finset.mem_insert,Finset.mem_singleton] at hZ
      exact hZ.elim (fun H=>(h₅N (H ▸ hZG)).elim) (fun H=>H ▸ hZG)
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro u hu
    rw [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hg₀
    · exact hSix
  · simp [hR,Finset.card_pair,show v 0≠v 6 from fun H=>by have F:=hv H; omega]

theorem sampling_unique_blocker_when_endpoint_missing (ed : E→Finset V)
    (u : Finset E) (e g : E) (a b : V) (he : ed e={a,b})
    (hU : Matching ed u) (hg : g∈u) (hga : a∈ed g) (hMiss : ∀ j∈u,b∉ed j) :
    blockers ed u e={g} := by
  ext j
  simp only [blockers,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hJ,hD⟩
    obtain ⟨z,hz⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hD
    obtain ⟨hZ,hZj⟩ := Finset.mem_inter.mp hz
    rw [he,Finset.mem_insert,Finset.mem_singleton] at hZ
    have ha : a∈ed j := hZ.elim (fun H=>H ▸ hZj) (fun H=>(hMiss j hJ (H ▸ hZj)).elim)
    by_contra H
    exact (Finset.disjoint_left.mp (hU j hJ g hg H)) ha hga
  · intro H
    subst j
    exact ⟨hg,Finset.not_disjoint_iff_nonempty_inter.mpr ⟨a,Finset.mem_inter.mpr ⟨by simp [he],hga⟩⟩⟩

#print axioms sampled_closing_edge_is_actual_far_end
#print axioms sampling_unique_blocker_when_endpoint_missing
end
end FKS
