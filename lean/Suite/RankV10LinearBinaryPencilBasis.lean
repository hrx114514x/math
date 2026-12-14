import Suite.RankV10ActualBinaryPencilBasis
import Suite.RankV10TallInjectiveHasMaximalMinor
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped Matrix Polynomial
namespace PPTRank
set_option maxHeartbeats 2350000

/-- The actual matrix of an injective linear map is injective on
coordinate vectors. -/
theorem matrix_of_injective_map_injective_mulVec
    {B E I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup E] [Module ℂ E]
    (b : Basis I ℂ B) (e : Basis J ℂ E)
    (T : B →ₗ[ℂ] E) (hT : Function.Injective T) :
    Function.Injective (LinearMap.toMatrix b e T).mulVec := by
  intro x y h
  obtain ⟨a,rfl⟩ := b.equivFun.surjective x
  obtain ⟨c,rfl⟩ := b.equivFun.surjective y
  have he : ⇑(e.repr (T a)) = ⇑(e.repr (T c)) := by
    simpa only [b.equivFun_apply,LinearMap.toMatrix_mulVec_repr] using h
  have hv := hT (e.repr.injective (Finsupp.ext (congrFun he)))
  rw [hv]

/-- A genuinely everywhere-injective linear binary pencil between
dimensions k and k+1 has a cofactor basis in any chosen source and
target bases. No maximal-minor witness is an input. -/
theorem injective_linear_binary_pencil_has_cofactor_basis
    {B E : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup E] [Module ℂ E]
    {k : ℕ} (b : Basis (Fin k) ℂ B) (e : Basis (Fin (k+1)) ℂ E)
    (U V : B →ₗ[ℂ] E)
    (hfinite : ∀ z : ℂ, Function.Injective (U+z • V)) (hinfty : Function.Injective V) :
    let f := signedTallMaximalMinors
      (affinePolynomialPencil (LinearMap.toMatrix b e U) (LinearMap.toMatrix b e V))
    LinearIndependent ℂ (fun i j : Fin (k+1) => (f j).coeff i) := by
  apply full_rank_binary_pencil_cofactor_coefficients_independent
  · intro z
    have h := matrix_of_injective_map_injective_mulVec b e (U+z • V) (hfinite z)
    rw [map_add,map_smul] at h
    exact injective_tall_matrix_has_actual_nonzero_maximal_minor _ h
  · exact injective_tall_matrix_has_actual_nonzero_maximal_minor _
      (matrix_of_injective_map_injective_mulVec b e V hinfty)

#print axioms matrix_of_injective_map_injective_mulVec
#print axioms injective_linear_binary_pencil_has_cofactor_basis
end PPTRank
