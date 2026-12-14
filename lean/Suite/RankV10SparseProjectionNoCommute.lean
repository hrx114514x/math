import Mathlib.Analysis.InnerProductSpace.Projection
import Suite.RankMatrixGram
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators

/-- A true PPT crossed family: each coordinate is a product row. -/
noncomputable def sparseRegularizationGram (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) :
    EuclideanSpace ℂ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℂ).symm ![x 0*y 0,x 1*y 1,(x 0+x 1)*y 2]

theorem sparse_regularization_is_actual_crossed_gram :
    CrossGram sparseRegularizationGram
      (fun x y => sparseRegularizationGram (fun i => star (x i)) y) := by
  intro x z y w
  simp [sparseRegularizationGram,PiLp.inner_apply,Fin.sum_univ_succ,
    RCLike.inner_apply,add_mul,mul_add]
  ring

theorem sparse_regularization_full_supports :
    (∀ x : Fin 2 → ℂ, (∀ y, sparseRegularizationGram x y=0) → x=0) ∧
    (∀ y : Fin 3 → ℂ, (∀ x, sparseRegularizationGram x y=0) → y=0) := by
  constructor
  · intro x h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) (h ![1,1,1])
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) (h ![1,1,1])
    change x 0*1=0 at h0
    change x 1*1=0 at h1
    simp at h0 h1
    funext i
    fin_cases i <;> assumption
  · intro y h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) (h ![1,1])
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) (h ![1,1])
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 2) (h ![1,1])
    change 1*y 0=0 at h0
    change 1*y 1=0 at h1
    change (1+1)*y 2=0 at h2
    have h2' : y 2=0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp at h0 h1
    funext i
    fin_cases i <;> assumption

def sparseProjectionZ : Matrix (Fin 3) (Fin 2) ℂ := !![1,0;0,1;1,1]
def sparseProjectionB : Matrix (Fin 3) (Fin 2) ℂ := !![1,0;0,0;0,0]
def sparseProjectionC : Matrix (Fin 3) (Fin 2) ℂ := !![0,0;0,1;0,0]
noncomputable def sparseProjectionT : Matrix (Fin 2) (Fin 2) ℂ := !![2/3,0;-1/3,0]
noncomputable def sparseProjectionS : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1/3;0,2/3]

theorem sparse_projection_reference_injective : Function.Injective sparseProjectionZ.mulVecLin := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [sparseProjectionZ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1
  funext i
  fin_cases i <;> assumption

/-- The orthogonal least-squares normal equations are literal, but
their normalized operators do not commute. -/
theorem sparse_regularization_normal_equations_do_not_force_commute :
    (sparseProjectionZᴴ*sparseProjectionZ)*sparseProjectionT = sparseProjectionZᴴ*sparseProjectionB ∧
    (sparseProjectionZᴴ*sparseProjectionZ)*sparseProjectionS = sparseProjectionZᴴ*sparseProjectionC ∧
    ¬Commute sparseProjectionT sparseProjectionS := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sparseProjectionZ,sparseProjectionB,sparseProjectionT,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sparseProjectionZ,sparseProjectionC,sparseProjectionS,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]
  · intro h
    have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h.eq
    norm_num [sparseProjectionT,sparseProjectionS,Matrix.mul_apply,Fin.sum_univ_succ] at hh

#print axioms sparse_regularization_is_actual_crossed_gram
#print axioms sparse_regularization_full_supports
#print axioms sparse_projection_reference_injective
#print axioms sparse_regularization_normal_equations_do_not_force_commute

/-- The three matrices in the normal equations are the actual slices of the
same crossed Gram family, not separately chosen numerical matrices. -/
theorem sparse_crossed_gram_reference_and_slice_matrices
    (x : Fin 2 → ℂ) :
    ((fun i => sparseRegularizationGram x ![1,1,1] i) = sparseProjectionZ.mulVec x) ∧
    ((fun i => sparseRegularizationGram x ![1,0,0] i) = sparseProjectionB.mulVec x) ∧
    ((fun i => sparseRegularizationGram x ![0,1,0] i) = sparseProjectionC.mulVec x) := by
  refine ⟨?_,?_,?_⟩ <;>
    (funext i; fin_cases i <;> simp [sparseRegularizationGram,sparseProjectionZ,sparseProjectionB,
      sparseProjectionC,Matrix.mulVec,dotProduct,Fin.sum_univ_succ])

#print axioms sparse_crossed_gram_reference_and_slice_matrices

noncomputable def sparseRegularizationReference :
    (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun x := sparseRegularizationGram x ![1,1,1]
  map_add' x z := by
    apply (EuclideanSpace.equiv (Fin 3) ℂ).injective
    funext i
    fin_cases i <;> simp [sparseRegularizationGram,add_mul] <;> ring
  map_smul' c x := by
    apply (EuclideanSpace.equiv (Fin 3) ℂ).injective
    funext i
    fin_cases i <;> simp [sparseRegularizationGram,add_mul] <;> ring

theorem sparse_regularization_is_literal_orthogonal_projection
    (x : Fin 2 → ℂ) :
    (LinearMap.range sparseRegularizationReference).orthogonalProjectionFn
      (sparseRegularizationGram x ![1,0,0]) =
        sparseRegularizationReference (sparseProjectionT.mulVec x) ∧
    (LinearMap.range sparseRegularizationReference).orthogonalProjectionFn
      (sparseRegularizationGram x ![0,1,0]) =
        sparseRegularizationReference (sparseProjectionS.mulVec x) := by
  constructor
  · apply Submodule.eq_orthogonalProjectionFn_of_mem_of_inner_eq_zero
    · exact ⟨_,rfl⟩
    rintro _ ⟨z,rfl⟩
    simp [sparseRegularizationReference,sparseRegularizationGram,sparseProjectionT,Matrix.mulVec,
      dotProduct,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply,map_sub,map_mul,map_div]
    norm_num [map_ofNat]
    ring
  · apply Submodule.eq_orthogonalProjectionFn_of_mem_of_inner_eq_zero
    · exact ⟨_,rfl⟩
    rintro _ ⟨z,rfl⟩
    simp [sparseRegularizationReference,sparseRegularizationGram,sparseProjectionS,Matrix.mulVec,
      dotProduct,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply,map_sub,map_mul,map_div]
    norm_num [map_ofNat]
    ring

#print axioms sparse_regularization_is_literal_orthogonal_projection

end PPTRank
