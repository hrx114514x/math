import Suite.PPTV15AnchorContrastForm
import Suite.PPTV15OrdinaryCover

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A F B : Type} [Fintype R] [Fintype F] [Fintype B]
variable [DecidableEq R] [DecidableEq F] [Nonempty F]
variable [AddCommGroup A] [Module ℂ A]
local notation "H" => R×R×F×F
local notation "form" => LeanSuite.GlueV10.form

noncomputable local instance (α : A) (U : F→Submodule ℂ A) :
    DecidableEq (AllTests (R:=R) α U) := Classical.decEq _

noncomputable local instance (α : A) (U : F→Submodule ℂ A)
    (q : AllTests (R:=R) α U) (p : H) : Decidable (validOrdinaryLabel α U q p) :=
  Classical.propDecidable _

theorem ordinaryAnchor_coordinates (α : A) (U : F→Submodule ℂ A)
    (q : AllTests (R:=R) α U) (p : AllTests (R:=R) α U×H) :
    ordinaryAnchor α U q p=(if p.1=q ∧ validOrdinaryLabel α U q p.2 then (1:ℂ) else 0) := by
  classical
  unfold ordinaryAnchor
  simp only [Finset.sum_apply]
  have e (h : H) : p=(q,h) ↔ p.1=q ∧ p.2=h := by
    rcases p with ⟨p,j⟩
    exact Iff.of_eq (Prod.mk.injEq _ _ _ _)
  rw [Finset.sum_eq_single p.2]
  · by_cases hq : p.1=q <;> by_cases h : validOrdinaryLabel α U q p.2 <;>
      simp [h,hq,Pi.single_apply,e]
  · intro h _ hh
    by_cases hv : validOrdinaryLabel α U q h <;>
      simp [hv,Pi.single_apply,e,Ne.symm hh]
  · simp

/-- With exact invalid-label support, the real omitted-label test
coefficient vector has the same marginal form as the padded block
indicator. Thus the validated contrast estimates apply to the true
ordinary anchor vectors used for restoration. -/
theorem actual_ordinary_anchor_marginal (α : A) (U : F→Submodule ℂ A)
    (X : Matrix ((AllTests (R:=R) α U×H)×B) ((AllTests (R:=R) α U×H)×B) ℂ)
    (hX : ∀ p q, (¬validOrdinaryLabel α U p.1.1 p.1.2 ∨ ¬validOrdinaryLabel α U q.1.1 q.1.2) →
      X p q=0) (q q' : AllTests (R:=R) α U) :
    form (bobMarginal X) (ordinaryAnchor α U q) (ordinaryAnchor α U q') =
      (collapseTest X q q').trace := by
  classical
  rw [← grouped_anchor_marginal_form]
  simp only [LeanSuite.GlueV10.form,dotProduct,Matrix.mulVec,Pi.star_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  by_cases hp : validOrdinaryLabel α U p.1 p.2 <;> by_cases hr : validOrdinaryLabel α U r.1 r.2
  · simp only [ordinaryAnchor_coordinates,groupedAnchor]
    by_cases pq : p.1=q <;> by_cases rq : r.1=q'
    · subst q q'
      simp [hp,hr]
    · subst q; simp [hp,rq]
    · subst q'; simp [hr,pq]
    · simp [pq,rq]
  · have e : bobMarginal X p r=0 := by
      simp only [bobMarginal,Matrix.of_apply]
      exact Finset.sum_eq_zero (fun j _ => hX (p,j) (r,j) (Or.inr hr))
    simp [e]
  · have e : bobMarginal X p r=0 := by
      simp only [bobMarginal,Matrix.of_apply]
      exact Finset.sum_eq_zero (fun j _ => hX (p,j) (r,j) (Or.inl hp))
    simp [e]
  · have e : bobMarginal X p r=0 := by
      simp only [bobMarginal,Matrix.of_apply]
      exact Finset.sum_eq_zero (fun j _ => hX (p,j) (r,j) (Or.inl hp))
    simp [e]

#print axioms actual_ordinary_anchor_marginal
end
end LeanSuite.PPTSlot
