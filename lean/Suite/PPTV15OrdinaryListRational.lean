import Suite.PPTV15RationalRestoredGeometry
import Suite.PPTV15OrdinaryTypeTraceClean
import Suite.PPTV15OrdinaryAnchorMarginal
import Suite.PPTV15ActualAnchorRestore

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {A R F : Type} [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F] [Nonempty F]
variable [AddCommGroup A] [Module ℂ A]
local notation "H" => R×R×F×F

theorem ordinaryAnchor_coeffRat (α : A) (U : F→Submodule ℂ A)
    (q : AllTests (R:=R) α U) (i : AllTests (R:=R) α U×H) :
    CoeffRat (ordinaryAnchor α U q i) := by
  classical
  rw [ordinaryAnchor_coordinates]
  split_ifs <;> first | exact coeffRat_one | exact coeffRat_zero

theorem ordinaryFirst_rational (α : A) (U : F→Submodule ℂ A) (h : H) :
    RationalColumnSpan (ordinaryFirst α U h) := by
  classical
  let v (q : AllTests (R:=R) α U) :=
    (if validOrdinaryLabel α U q h then Pi.single (q,h) (1:ℂ) else 0 :
      (AllTests (R:=R) α U×H)→ℂ)
  have vr (q : AllTests (R:=R) α U) (i : AllTests (R:=R) α U×H) : CoeffRat (v q i) := by
    unfold v
    split_ifs
    · by_cases he : i=(q,h)
      · subst i; simp only [Pi.single_eq_same]; exact coeffRat_one
      · rw [Pi.single_eq_of_ne he]; exact coeffRat_zero
    · exact coeffRat_zero
  have eq : Submodule.span ℂ (Set.range v)=ordinaryFirst α U h := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro w ⟨q,rfl⟩
      unfold v
      split_ifs with hv
      · exact Submodule.subset_span ⟨q,hv,rfl⟩
      · exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro w ⟨q,hq,rfl⟩
      exact Submodule.subset_span ⟨q,if_pos hq⟩
  rw [← eq]
  exact rationalColumnSpan_span_coeffRat v vr

#print axioms ordinaryAnchor_coeffRat
#print axioms ordinaryFirst_rational
end
end LeanSuite.PPTSlot
