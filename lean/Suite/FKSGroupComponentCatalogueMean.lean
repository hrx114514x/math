import Suite.FKSGroupComponentCatalogue
import Suite.FKSGroupComponentTreeCertificate

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t : Finset E}

/-- Component estimates for the literal sampled catalogue residual imply
the net comparison on the catalogue means used by the one-sided account. -/
theorem actual_catalogue_pair_over_ties
    (L : BlockerAssignment ed h s) (R : BlockerAssignment ed h t)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e) (hrank : ∀ e, 2 ≤ (ed e).card)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (B : ∀ c : E → Option V, RetainedStarCatalogue ed (L.partLabel c))
    (D : ∀ d : E → Option V, RetainedStarCatalogue ed (R.partLabel d))
    (rB rD : (E → Option V) → Finset E → E → ℕ)
    (hBS : ∀ c l, l ∈ (B c).stars → ∃ f ∈ s, l=Sum.inl f)
    (hDT : ∀ d l, l ∈ (D d).stars → ∃ f ∈ t, l=Sum.inl f)
    (H : ∀ c ∈ L.allTieChoices, ∀ d ∈ R.allTieChoices, ∀ C ∈ listedMatchingComponents ed s t,
      ActualComponentCertificates L R C
        (∑ g ∈ rightMatchingComponent ed s t C,(D d).pivotResidual (rD d) s g)
        (∑ f ∈ leftMatchingComponent ed s t C,(B c).pivotResidual (rB c) t f)) :
    (∑ e ∈ s,ordinaryChoiceMean R e)+(∑ e ∈ t,ordinaryChoiceMean L e)+
      conditionalFiniteMean R.allTieChoices (fun d => (D d).totalResidual (rD d) s)+
      conditionalFiniteMean L.allTieChoices (fun c => (B c).totalResidual (rB c) t)
        ≤ netLinkBudget ed s t := by
  have hA (d : E → Option V) :=
    (D d).right_totalResidual_components (rD d) s t (hDT d)
  have hB (c : E → Option V) :=
    (B c).left_totalResidual_components (rB c) s t (hBS c)
  have H' := actual_pair_over_ties_tree_certificate L R hedge hh hrank hs ht _ _ H
  simp only [hA,hB] at H'
  exact H'

#print axioms actual_catalogue_pair_over_ties
end
end FKS
