import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Operations
namespace PPTRank
open scoped BigOperators Matrix

/-- Changing equations by a square coordinate matrix of unit determinant
does not alter the literal local ideal. In the clean Segre chart the
coordinates are the normal coordinates and this matrix is the Jacobian
plus terms in the closed-point maximal ideal. -/
theorem clean_chart_unit_det_preserves_equations_ideal
    {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (A : Matrix I I R) (hA : IsUnit A.det) (x : I→R) :
    Ideal.span (Set.range (A *ᵥ x))=Ideal.span (Set.range x) := by
  have hle (M : Matrix I I R) (v : I→R) :
      Ideal.span (Set.range (M *ᵥ v))≤Ideal.span (Set.range v) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ∑ j,M i j * v j ∈ Ideal.span (Set.range v)
    exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)
  apply le_antisymm (hle A x)
  have h := hle A⁻¹ (A *ᵥ x)
  rwa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hA,Matrix.one_mulVec] at h

#print axioms clean_chart_unit_det_preserves_equations_ideal
end PPTRank
