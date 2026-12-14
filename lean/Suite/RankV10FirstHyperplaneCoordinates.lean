import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

namespace PPTRank

/-- A genuine first hyperplane gives one extra first direction
and the actual two linear coordinate maps. -/
theorem first_hyperplane_has_actual_linear_coordinates
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (U : Submodule ℂ A) (dU : Module.finrank ℂ U+1=Module.finrank ℂ A) :
    ∃ (h : A) (α : A→ₗ[ℂ] U) (β : A→ₗ[ℂ] ℂ),
      h≠0 ∧ ∀ a,(α a:A)+β a•h=a := by
  classical
  obtain ⟨H,hH⟩ := Submodule.exists_isCompl U
  have hd := Submodule.finrank_add_eq_of_isCompl hH
  have dH : Module.finrank ℂ H=1 := by omega
  let e := Module.finBasis ℂ H
  let i : Fin (Module.finrank ℂ H) := ⟨0,by omega⟩
  let h : A := e i
  let α := U.linearProjOfIsCompl H hH
  let P := H.linearProjOfIsCompl U hH.symm
  let β := (LinearMap.proj i).comp (e.equivFun.toLinearMap.comp P)
  refine ⟨h,α,β,?_,?_⟩
  · intro z
    exact e.ne_zero i (Subtype.ext z)
  · intro a
    have hh : β a•e i=P a := by
      -- The only term of the actual coordinate sum is i.
      have hs : (∑ x, e.equivFun (P a) x•e x)= e.equivFun (P a) i•e i := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          exfalso
          apply hj
          apply Fin.ext
          have d := j.isLt
          change j.val=0
          omega
        · simp
      exact hs.symm.trans (e.sum_equivFun (P a))
    have hh' : β a•h=(P a:A) := congrArg Subtype.val hh
    rw [hh']
    exact Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hH a

end PPTRank
