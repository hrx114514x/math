import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Any real representation of rational data by independent rational
    columns has rational coefficients. A rational linear left inverse
    is applied before scalar transport; no enumeration of real roots. -/
theorem rational_coefficients_of_independent_columns (A : I → J → ℚ) (z : J → ℚ)
    (c : I → ℝ) (hInd : LinearIndependent ℝ (fun i j => (A i j:ℝ)))
    (hz : ∀ j, (∑ i,c i*(A i j:ℝ))=(z j:ℝ)) :
    ∃ b : I → ℚ, ∀ i, (b i:ℝ)=c i := by
  classical
  let L : (I→ℚ) →ₗ[ℚ] (J→ℚ) :=
    ∑ i : I, LinearMap.smulRight (LinearMap.proj i) (A i)
  have hL (a : I→ℚ) (j : J) : L a j=∑ i,a i*A i j := by
    simp [L,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hinj : LinearMap.ker L=(⊥ : Submodule ℚ (I→ℚ)) := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have Hreal : (∑ i,(u i:ℝ) • (fun j => (A i j:ℝ)))=0 := by
      funext j
      have H := congrFun hu j
      change L u j=0 at H
      rw [hL] at H
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_sum,Rat.cast_mul,
        Rat.cast_zero,Pi.zero_apply] using congrArg (fun r : ℚ => (r:ℝ)) H
    have H := (Fintype.linearIndependent_iff.mp hInd) (fun i => (u i:ℝ)) Hreal
    funext i
    change u i = 0
    have hi : (u i:ℝ)=0 := H i
    exact_mod_cast hi
  obtain ⟨B,hB⟩ := L.exists_leftInverse_of_injective hinj
  have hBl (i : I) : B (A i)=Pi.single i 1 := by
    have HH := DFunLike.congr_fun hB (Pi.single i 1)
    change B (L (Pi.single i 1))=Pi.single i 1 at HH
    have HL : L (Pi.single i 1)=A i := by
      funext j
      rw [hL]
      simp [Pi.single_apply,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq]
    rwa [HL] at HH
  let D (i : I) (j : J) : ℚ := B (Pi.single j 1) i
  have hD (u : J→ℚ) (i : I) : B u i=∑ j,u j * D i j := by
    have hU : (∑ j : J, u j • ((Pi.single j 1) : J → ℚ))=u := by
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,
        Finset.sum_ite_eq,Finset.sum_ite_eq']
    calc
      B u i = B (∑ j : J,u j • ((Pi.single j 1) : J→ℚ)) i := congrArg (fun y => B y i) hU.symm
      _ = _ := by simp [D,map_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine ⟨B z,fun i => ?_⟩
  rw [hD,Rat.cast_sum]
  simp_rw [Rat.cast_mul,← hz,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum,← Rat.cast_mul,← Rat.cast_sum,← hD,hBl]
  have H (j : I) : c j * ((if i=j then 1 else 0 : ℚ):ℝ) = if j=i then c i else 0 := by
    by_cases h : j=i
    · subst j
      simp
    · simp [h,Ne.symm h]
  simp [Pi.single_apply,H,Finset.sum_ite_eq']

#print axioms rational_coefficients_of_independent_columns
end
end FKS
