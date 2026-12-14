import Suite.FKSGroupComponentFinal
import Suite.FKSGroupComponentAverages

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s t : Finset E}

/-- In one fixed optimum pair, use the actual Cartesian tie laws
on both orientations. The covering-side charges depend on the
opposite partition's tie choices, exactly as in the paper. -/
theorem actual_pair_over_ties
    (L : BlockerAssignment edges h s) (R : BlockerAssignment edges h t)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (edges e).card)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (rhoA rhoB : (E → Option V) → MatchingLinkComponent edges s t → ℝ)
    (H : ∀ c ∈ L.allTieChoices, ∀ d ∈ R.allTieChoices, ∀ C ∈ listedMatchingComponents edges s t,
      let a := leftMatchingComponent edges s t C
      let b := rightMatchingComponent edges s t C
      SideResidualProfile edges a b (rhoA d C) ∧ SideResidualProfile edges b a (rhoB c C) ∧
      (b.card=1 → (∀ e ∈ a, h (R.pivot e) < 2*loss edges t h e) → rhoA d C = 0) ∧
      (a.card=1 → (∀ e ∈ b, h (L.pivot e) < 2*loss edges s h e) → rhoB c C = 0) ∧
      (a.card=3 → b.card=3 → ThreeSideCertificate L R a b (rhoA d C) (rhoB c C))) :
    (∑ e ∈ s,ordinaryChoiceMean R e)+(∑ e ∈ t,ordinaryChoiceMean L e)+
      conditionalFiniteMean R.allTieChoices (fun d => ∑ C ∈ listedMatchingComponents edges s t,rhoA d C)+
      conditionalFiniteMean L.allTieChoices (fun c => ∑ C ∈ listedMatchingComponents edges s t,rhoB c C)
        ≤ netLinkBudget edges s t := by
  apply conditional_two_means_bound R.allTieChoices L.allTieChoices
    R.allTieChoices_nonempty L.allTieChoices_nonempty
  intro d hd c hc
  exact actual_pair_component_comparison L R hedge hh hrank hs ht (rhoA d) (rhoB c)
    (H c hc d hd)

#print axioms actual_pair_over_ties
end
end FKS
