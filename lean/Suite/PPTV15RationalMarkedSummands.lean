import Suite.PPTV15RationalAnchorDecomposition
import Suite.PPTV15RationalIntersection
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {F A : Type} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]

/-- The original variable allowed set can be handled directly:
rational pieces on the allowed old directions sum to the anchor,
with all other summands concretely padded by zero. -/
theorem rational_marked_summands (U : F→Submodule ℂ (A→ℂ)) (hU : ∀ i, RationalColumnSpan (U i))
    (J : Finset F) (α : A→ℚ)
    (hα : (fun d => (α d:ℂ))∈⨆ i∈J, U i) :
    ∃ u : F→A→ℚ,
      (∀ i, (fun d => (u i d:ℂ))∈U i) ∧
      (∀ i, i∉J → u i=0) ∧ (∑ i, u i)=α := by
  classical
  choose n E hE using hU
  let A' := fun i : J => U i.1
  have hx : (fun d => (α d:ℂ))∈⨆ i : J, A' i := by
    change (fun d => (α d:ℂ))∈⨆ i : (↑J : Set F), U i.1
    rw [iSup_subtype'' (↑J : Set F) U]
    exact hα
  obtain ⟨v,hv,hs⟩ := rational_anchor_decomposes A' (fun i : J => Fin (n i.1))
    (fun i : J => E i.1) (fun i => hE i.1) α hx
  let u (i : F) : A→ℚ := if h : i∈J then v ⟨i,h⟩ else 0
  refine ⟨u,?_,fun i hi => by simp [u,hi],?_⟩
  · intro i
    by_cases h : i∈J
    · simpa [u,h] using hv ⟨i,h⟩
    · simp only [u,dif_neg h,Pi.zero_apply,Rat.cast_zero]
      exact (U i).zero_mem
  · unfold u
    rw [← Finset.sum_attach_eq_sum_dite]
    exact hs

#print axioms rational_marked_summands
end
end LeanSuite.PPTSlot
