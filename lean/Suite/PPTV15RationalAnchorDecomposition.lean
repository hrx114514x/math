import Suite.PPTV15RationalSpanSelection
import Mathlib.LinearAlgebra.DFinsupp

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]

/-- Rational designated summands actually exist for every rational
anchor in a finite sum of rationally spanned complex subspaces.
Apply this to the subtype of allowed marks of each test slot. -/
theorem rational_anchor_decomposes
    (U : I→Submodule ℂ (D→ℂ)) (J : I→Type) [∀ i,Fintype (J i)]
    (P : ∀ i, Matrix D (J i) ℚ)
    (hp : ∀ i v, v∈U i ↔ ∃ c : J i→ℂ, cplxRatBasis (P i)*ᵥc=v)
    (a : D→ℚ) (ha : (fun d => (a d:ℂ))∈⨆ i,U i) :
    ∃ v : I→D→ℚ, (∀ i, (fun d => (v i d:ℂ))∈U i) ∧
      (∑ i, v i)=a := by
  classical
  have hA : (fun d => (a d:ℂ))∈⨆ i∈(Finset.univ : Finset I),U i := by simpa using ha
  obtain ⟨z,hz⟩ := (Submodule.mem_iSup_finset_iff_exists_sum U _).mp hA
  choose c hc using fun i => (hp i ((z i):D→ℂ)).mp (z i).property
  let E : Matrix D (Σ i,J i) ℚ := fun d p => P p.1 d p.2
  let v : (Σ i,J i)→ℂ := fun p => c p.1 p.2
  have he : cplxRatBasis E*ᵥv=(fun d => (a d:ℂ)) := by
    ext d
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma,cplxRatBasis,Matrix.map_apply,E,v]
    have e (i : I) : (∑ j, (Rat.castHom ℂ) (P i d j) * c i j)=(z i : D→ℂ) d :=
      congrFun (hc i) d
    simp_rw [e]
    simpa only [Finset.sum_apply] using congrFun hz d
  obtain ⟨w,hw⟩ := rational_linear_solution_of_complex E a ⟨v,he⟩
  let wj (i : I) : J i→ℚ := fun j => w ⟨i,j⟩
  let X (i : I) : D→ℚ := P i*ᵥwj i
  refine ⟨X,?_,?_⟩
  · intro i
    apply (hp i _).mpr
    exact ⟨fun j => (wj i j:ℂ),ratMulVec_cast (P i) (wj i)⟩
  · ext d
    simp only [Finset.sum_apply,X,Matrix.mulVec,dotProduct,wj]
    have e := congrFun hw d
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sigma,E] using e

#print axioms rational_anchor_decomposes
end
end LeanSuite.PPTSlot
