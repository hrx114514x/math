import Suite.FKSGroupComponentMeanFinal

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t : Finset E}

def ActualComponentCertificates
    (L : BlockerAssignment ed h s) (R : BlockerAssignment ed h t)
    (C : MatchingLinkComponent ed s t) (rhoA rhoB : ℝ) : Prop :=
    let a := leftMatchingComponent ed s t C
    let b := rightMatchingComponent ed s t C
    SideResidualProfile ed a b rhoA ∧ SideResidualProfile ed b a rhoB ∧
    (b.card=1 → (∀ e ∈ a, h (R.pivot e) < 2*loss ed t h e) → rhoA = 0) ∧
    (a.card=1 → (∀ e ∈ b, h (L.pivot e) < 2*loss ed s h e) → rhoB = 0) ∧
    (a.card+b.card=(componentLinks ed a b).card+1 →
      a.card=3 → b.card=3 → ThreeSideCertificate L R a b rhoA rhoB)

/-- The exceptional 3×3 certificate is required only on trees. -/
theorem component_actual_budget_tree_cert
    (L : BlockerAssignment ed h s) (R : BlockerAssignment ed h t)
    (C : MatchingLinkComponent ed s t)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (ed e).card)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (rhoA rhoB : ℝ) (H : ActualComponentCertificates L R C rhoA rhoB) :
    componentActualExpectedCost L R (leftMatchingComponent ed s t C)
      (rightMatchingComponent ed s t C) rhoA rhoB ≤
      2*((actualComponentLinks ed s t C).card:ℝ)-(actualComponentVertices ed s t C).card := by
  classical
  let a := leftMatchingComponent ed s t C
  let b := rightMatchingComponent ed s t C
  obtain ⟨PA,PB,HA,HB,Hthree⟩ := H
  by_cases htree : a.card+b.card = (componentLinks ed a b).card+1
  · exact component_actual_budget L R C hedge hh hrank hs ht rhoA rhoB PA PB HA HB (Hthree htree)
  · rw [actualComponentVertices_card,actualComponentLinks_card,Nat.cast_add]
    have HC := actual_component_graph_card_cases ed s t C
    rcases HC with ⟨_,H⟩|⟨_,H⟩
    · rw [actualComponentVertices_card,actualComponentLinks_card] at H
      exact (htree H).elim
    · rw [actualComponentVertices_card,actualComponentLinks_card] at H
      exact component_actual_large_or_cycle L R PA PB hrank (Or.inl H)

theorem actual_pair_component_comparison_tree_certificate
    (L : BlockerAssignment ed h s) (R : BlockerAssignment ed h t)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (ed e).card)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (rhoA rhoB : MatchingLinkComponent ed s t → ℝ)
    (H : ∀ C ∈ listedMatchingComponents ed s t, ActualComponentCertificates L R C (rhoA C) (rhoB C)) :
    (∑ e ∈ s,ordinaryChoiceMean R e)+(∑ e ∈ t,ordinaryChoiceMean L e)+
    (∑ C ∈ listedMatchingComponents ed s t,rhoA C)+(∑ C ∈ listedMatchingComponents ed s t,rhoB C)
      ≤ netLinkBudget ed s t := by
  have HE (C : MatchingLinkComponent ed s t) (hC : C ∈ listedMatchingComponents ed s t) :=
    component_actual_budget_tree_cert L R C hedge hh hrank hs ht (rhoA C) (rhoB C) (H C hC)
  have K := conditional_component_cost_sum ed s t _ HE
  unfold componentActualExpectedCost at K
  simp only [Finset.sum_add_distrib,sum_left_matchingComponents,sum_right_matchingComponents] at K
  exact K

theorem actual_pair_over_ties_tree_certificate
    (L : BlockerAssignment ed h s) (R : BlockerAssignment ed h t)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (ed e).card)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (rhoA rhoB : (E → Option V) → MatchingLinkComponent ed s t → ℝ)
    (H : ∀ c ∈ L.allTieChoices, ∀ d ∈ R.allTieChoices, ∀ C ∈ listedMatchingComponents ed s t,
      ActualComponentCertificates L R C (rhoA d C) (rhoB c C)) :
    (∑ e ∈ s,ordinaryChoiceMean R e)+(∑ e ∈ t,ordinaryChoiceMean L e)+
      conditionalFiniteMean R.allTieChoices (fun d => ∑ C ∈ listedMatchingComponents ed s t,rhoA d C)+
      conditionalFiniteMean L.allTieChoices (fun c => ∑ C ∈ listedMatchingComponents ed s t,rhoB c C)
        ≤ netLinkBudget ed s t := by
  apply conditional_two_means_bound R.allTieChoices L.allTieChoices
    R.allTieChoices_nonempty L.allTieChoices_nonempty
  intro d hd c hc
  exact actual_pair_component_comparison_tree_certificate L R hedge hh hrank hs ht (rhoA d) (rhoB c)
    (H c hc d hd)

#print axioms actual_pair_over_ties_tree_certificate
end
end FKS
