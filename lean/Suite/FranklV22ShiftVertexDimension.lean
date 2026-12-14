import Suite.FranklV22ShiftExtremeSupport
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FranklV22ShiftVertexDimension
open Finset
variable {J C : Type*} [Fintype J] [Fintype C]

noncomputable def constraints (coeff : C→J→ℝ) : (J→ℝ) →ₗ[ℝ] (C→ℝ) where
  toFun d c := ∑ i, d i*coeff c i
  map_add' d e := by ext c; simp [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a d := by ext c; simp [mul_assoc, ←mul_sum]

/-- More support indices than linear constraints yields a genuine nonzero
null direction. No independence of the constraint rows is assumed. -/
theorem nonzero_null (coeff : C→J→ℝ) (h : Fintype.card C < Fintype.card J) :
    ∃ d : J→ℝ, d≠0 ∧ ∀ c,∑ i,d i*coeff c i=0 := by
  let L := constraints coeff
  have nhi : ¬Function.Injective L := by
    intro hi
    have hf := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi, Module.finrank_self, sum_const,card_univ,nsmul_eq_mul,mul_one] at hf
    omega
  by_contra hn
  apply nhi
  intro d e he
  have hK : L (d-e)=0 := by rw [map_sub,he,sub_self]
  by_contra hne
  have hzero : d-e≠0 := sub_ne_zero.mpr hne
  apply hn
  refine ⟨d-e,hzero,?_⟩
  intro c
  exact congr_fun hK c

end FranklV22ShiftVertexDimension
#print axioms FranklV22ShiftVertexDimension.nonzero_null
