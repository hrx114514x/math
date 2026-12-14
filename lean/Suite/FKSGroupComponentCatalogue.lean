import Suite.FKSGroupComponentFinal
import Suite.FKSGroupComponentResidualDef
import Suite.FKSRetainBudgetAllPay

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}
variable {label : E → E ⊕ E}

theorem RetainedStarCatalogue.totalResidual_eq_pivot_sum
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t s : Finset E)
    (hstar : ∀ l ∈ B.stars, ∃ f ∈ s, l = Sum.inl f) :
    B.totalResidual rank t = ∑ f ∈ s,B.pivotResidual rank t f := by
  classical
  let chosen := s.filter (fun f => Sum.inl f ∈ B.stars)
  have Himage : B.stars = chosen.image Sum.inl := by
    ext l
    constructor
    · intro hl
      obtain ⟨f,hf,rfl⟩ := hstar l hl
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hl⟩,rfl⟩
    · intro hl
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hl
      exact (Finset.mem_filter.mp hf).2
  have Hsub : B.totalResidual rank t = ∑ l ∈ B.stars,B.residualAt rank t l := by
    rw [Finset.sum_subtype B.stars (fun _ => Iff.rfl)]
    unfold RetainedStarCatalogue.totalResidual
    apply Finset.sum_congr rfl
    intro l _
    simp [RetainedStarCatalogue.residualAt,l.2]
  rw [Hsub]
  -- Changing the finite index does not change catalogue/star data.
  calc
    _ = ∑ l ∈ chosen.image Sum.inl,B.residualAt rank t l := by
      exact congrArg (fun K => ∑ l ∈ K,B.residualAt rank t l) Himage
    _ = ∑ f ∈ chosen,B.pivotResidual rank t f := by
      unfold RetainedStarCatalogue.pivotResidual
      rw [Finset.sum_image]
      exact fun _ _ _ _ H => Sum.inl.inj H
    _ = _ := by
      dsimp only [chosen]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      by_cases H : Sum.inl f ∈ B.stars <;>
        simp [H,RetainedStarCatalogue.pivotResidual,RetainedStarCatalogue.residualAt]

theorem RetainedStarCatalogue.left_totalResidual_components
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (s t : Finset E)
    (hstar : ∀ l ∈ B.stars, ∃ f ∈ s, l = Sum.inl f) :
    (∑ C ∈ listedMatchingComponents ed s t,
       ∑ f ∈ leftMatchingComponent ed s t C,B.pivotResidual rank t f) =
      B.totalResidual rank t :=
  (sum_left_matchingComponents ed s t _).trans (B.totalResidual_eq_pivot_sum rank t s hstar).symm

theorem RetainedStarCatalogue.right_totalResidual_components
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (s t : Finset E)
    (hstar : ∀ l ∈ B.stars, ∃ f ∈ t, l = Sum.inl f) :
    (∑ C ∈ listedMatchingComponents ed s t,
       ∑ f ∈ rightMatchingComponent ed s t C,B.pivotResidual rank s f) =
      B.totalResidual rank s :=
  (sum_right_matchingComponents ed s t _).trans (B.totalResidual_eq_pivot_sum rank s t hstar).symm

#print axioms RetainedStarCatalogue.totalResidual_eq_pivot_sum
#print axioms RetainedStarCatalogue.left_totalResidual_components
#print axioms RetainedStarCatalogue.right_totalResidual_components
end
end FKS
