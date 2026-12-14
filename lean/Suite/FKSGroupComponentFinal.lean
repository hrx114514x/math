import Suite.FKSGroupComponentSix

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s t : Finset E}

/-- Full per-component comparison conditional only on the local
cover-list residual estimates and explicit 3×3/activation certificates. -/
theorem component_actual_budget
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (C : MatchingLinkComponent edges s t)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (edges e).card)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (rhoA rhoB : ℝ) :
    let a := leftMatchingComponent edges s t C
    let b := rightMatchingComponent edges s t C
    SideResidualProfile edges a b rhoA → SideResidualProfile edges b a rhoB →
    (b.card=1 → (∀ e ∈ a, h (R.pivot e) < 2*loss edges t h e) → rhoA = 0) →
    (a.card=1 → (∀ e ∈ b, h (L.pivot e) < 2*loss edges s h e) → rhoB = 0) →
    (a.card=3 → b.card=3 → ThreeSideCertificate L R a b rhoA rhoB) →
    componentActualExpectedCost L R a b rhoA rhoB ≤
      2*((actualComponentLinks edges s t C).card:ℝ)-(actualComponentVertices edges s t C).card := by
  classical
  intro a b PA PB hnoA hnoB h3
  have F : ComponentFace edges h s t a b := actual_component_face edges h s t C hedge hh hs ht
  obtain ⟨HA,HB⟩ := actual_component_nonempty_sides edges h s t C hedge hh hs ht
  have ha : 1 ≤ a.card := Finset.card_pos.mpr HA
  have hb : 1 ≤ b.card := Finset.card_pos.mpr HB
  have HC := actual_component_graph_card_cases edges s t C
  have Hn : (actualComponentVertices edges s t C).card = a.card+b.card :=
    actualComponentVertices_card edges s t C
  have Hd : (actualComponentLinks edges s t C).card = (componentLinks edges a b).card :=
    actualComponentLinks_card edges s t C
  rw [Hn,Hd,Nat.cast_add]
  rcases HC with ⟨_,Htree⟩ | ⟨_,Hcyc⟩
  · rw [Hn,Hd] at Htree
    by_cases hbig : 7 ≤ a.card+b.card
    · exact component_actual_large_or_cycle L R PA PB hrank (Or.inr ⟨hbig,Htree⟩)
    · by_cases h6 : a.card+b.card=6
      · have H := component_actual_six F L R PA PB hh hrank ha hb h6 Htree h3
        have Hd' : (componentLinks edges a b).card = 5 := by omega
        norm_num [Hd']
        have H6' : (a.card:ℝ)+(b.card:ℝ)=6 := by exact_mod_cast h6
        linarith only [H,H6']
      · exact component_actual_small_tree F L R PA PB hh hrank ha hb (by omega) Htree hnoA hnoB
  · rw [Hn,Hd] at Hcyc
    exact component_actual_large_or_cycle L R PA PB hrank (Or.inl Hcyc)

theorem sum_left_matchingComponents {M : Type} [AddCommMonoid M]
    (edges : E → Finset V) (s t : Finset E) (f : E → M) :
    (∑ C ∈ listedMatchingComponents edges s t,
      ∑ e ∈ leftMatchingComponent edges s t C, f e) = ∑ e ∈ s,f e := by
  classical
  let p : ↥s → MatchingLinkComponent edges s t := fun e => linkComponentMk edges s t (.inl e)
  have hmap (e : ↥s) (_ : e ∈ s.attach) : p e ∈ listedMatchingComponents edges s t :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  unfold leftMatchingComponent
  simp_rw [Finset.sum_image (Set.injOn_of_injective Subtype.val_injective)]
  exact (Finset.sum_fiberwise_of_maps_to (g := p) hmap (fun u => f u.1)).trans
    (Finset.sum_attach s f)

theorem sum_right_matchingComponents {M : Type} [AddCommMonoid M]
    (edges : E → Finset V) (s t : Finset E) (f : E → M) :
    (∑ C ∈ listedMatchingComponents edges s t,
      ∑ e ∈ rightMatchingComponent edges s t C, f e) = ∑ e ∈ t,f e := by
  classical
  let p : ↥t → MatchingLinkComponent edges s t := fun e => linkComponentMk edges s t (.inr e)
  have hmap (e : ↥t) (_ : e ∈ t.attach) : p e ∈ listedMatchingComponents edges s t :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  unfold rightMatchingComponent
  simp_rw [Finset.sum_image (Set.injOn_of_injective Subtype.val_injective)]
  exact (Finset.sum_fiberwise_of_maps_to (g := p) hmap (fun u => f u.1)).trans
    (Finset.sum_attach t f)

/-- Sum of conditional ordinary and residual charges for an entire
actual pair of optimum matchings. Residuals may depend on both draws;
nothing assumes independence between activation and the second draw. -/
theorem actual_pair_component_comparison
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (edges e).card)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (rhoA rhoB : MatchingLinkComponent edges s t → ℝ)
    (H : ∀ C ∈ listedMatchingComponents edges s t,
      let a := leftMatchingComponent edges s t C
      let b := rightMatchingComponent edges s t C
      SideResidualProfile edges a b (rhoA C) ∧ SideResidualProfile edges b a (rhoB C) ∧
      (b.card=1 → (∀ e ∈ a, h (R.pivot e) < 2*loss edges t h e) → rhoA C = 0) ∧
      (a.card=1 → (∀ e ∈ b, h (L.pivot e) < 2*loss edges s h e) → rhoB C = 0) ∧
      (a.card=3 → b.card=3 → ThreeSideCertificate L R a b (rhoA C) (rhoB C))) :
    (∑ e ∈ s,ordinaryChoiceMean R e)+(∑ e ∈ t,ordinaryChoiceMean L e)+
    (∑ C ∈ listedMatchingComponents edges s t,rhoA C)+(∑ C ∈ listedMatchingComponents edges s t,rhoB C)
      ≤ netLinkBudget edges s t := by
  have HE (C : MatchingLinkComponent edges s t) (hC : C ∈ listedMatchingComponents edges s t) :=
    component_actual_budget L R C hedge hh hrank hs ht (rhoA C) (rhoB C)
      (H C hC).1 (H C hC).2.1 (H C hC).2.2.1 (H C hC).2.2.2.1 (H C hC).2.2.2.2
  have K := conditional_component_cost_sum edges s t _ HE
  unfold componentActualExpectedCost at K
  simp only [Finset.sum_add_distrib,sum_left_matchingComponents,sum_right_matchingComponents] at K
  exact K

#print axioms component_actual_budget
#print axioms sum_left_matchingComponents
#print axioms sum_right_matchingComponents
#print axioms actual_pair_component_comparison
end
end FKS
