import Suite.PPTProductZerosSymmetricInclusion
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ConjTranspose

namespace LeanSuite.PPTSlot
open Matrix Finset Real
open scoped Matrix BigOperators

noncomputable def pencilInputSymInclusionC (j : ℕ) :
    Matrix (Fin j→Fin 3) (PencilInputPowerHist j) ℂ :=
  fun u a=>pencilInputSymInclusion j u a

theorem pencil_input_symmetric_complex_isometry (j : ℕ) :
    (pencilInputSymInclusionC j)ᴴ * pencilInputSymInclusionC j =
      (1 : Matrix (PencilInputPowerHist j) (PencilInputPowerHist j) ℂ) := by
  classical
  ext a b
  have H := congrArg (fun M : Matrix (PencilInputPowerHist j) (PencilInputPowerHist j) ℝ => M a b)
    (pencil_input_symmetric_inclusion_isometry j)
  change ((pencilInputSymInclusion j)ᵀ * pencilInputSymInclusion j) a b =
    (1 : Matrix (PencilInputPowerHist j) (PencilInputPowerHist j) ℝ) a b at H
  simp only [Matrix.mul_apply,Matrix.transpose_apply] at H
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,pencilInputSymInclusionC,
    Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul]
  have HC := map_sum Complex.ofRealHom
    (fun x=>pencilInputSymInclusion j x a*pencilInputSymInclusion j x b) univ
  change (((∑ x,pencilInputSymInclusion j x a*pencilInputSymInclusion j x b):ℝ):ℂ) =
    ∑ x,((pencilInputSymInclusion j x a*pencilInputSymInclusion j x b:ℝ):ℂ) at HC
  rw [←HC,H]
  by_cases E : a=b <;> simp [Matrix.one_apply,E]

noncomputable def pencilInputSymCoordinates (j : ℕ) (f : (Fin j→Fin 3)→ℂ) :
    PencilInputPowerHist j→ℂ :=
  fun a=>((√((pencilInputPowerFiber a).card:ℝ):ℝ):ℂ)*f a.property.choose

/-- The isometric inclusion actually parametrizes the functions constant
on tuple multiplicities, not merely a collection of selected columns. -/
theorem pencil_input_symmetric_span (j : ℕ) (f : (Fin j→Fin 3)→ℂ)
    (flat : ∀ u v, pencilInputPowersCounts u=pencilInputPowersCounts v → f u=f v) :
    pencilInputSymInclusionC j *ᵥ pencilInputSymCoordinates j f=f := by
  classical
  funext u
  let a : PencilInputPowerHist j := ⟨pencilInputPowersCounts u,⟨u,rfl⟩⟩
  have A : u∈pencilInputPowerFiber a := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have Z : 0<√((pencilInputPowerFiber a).card:ℝ) :=
    sqrt_pos.2 (Nat.cast_pos.mpr (pencilInputPowerFiber_pos a))
  have NZ : ((√((pencilInputPowerFiber a).card:ℝ):ℝ):ℂ)≠0 := by exact_mod_cast Z.ne'
  rw [Matrix.mulVec,dotProduct,sum_eq_single a]
  · have E : f a.property.choose=f u := flat _ _ a.property.choose_spec
    simp only [pencilInputSymInclusionC,pencilInputSymInclusion, if_pos A,
      pencilInputSymCoordinates,E,Complex.ofReal_inv]
    rw [←mul_assoc,inv_mul_cancel₀ NZ,one_mul]
  · intro b h hb
    have U : u∉pencilInputPowerFiber b := by
      intro M
      apply hb
      exact Subtype.ext (mem_filter.mp M).2.symm
    simp only [pencilInputSymInclusionC,pencilInputSymInclusion,if_neg U,Complex.ofReal_zero,zero_mul]
  · simp

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_input_symmetric_complex_isometry
#print axioms LeanSuite.PPTSlot.pencil_input_symmetric_span
