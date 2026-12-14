import Suite.RankV10ActualSegrePolynomialNormalMatrix
import Mathlib.RingTheory.Ideal.Operations
namespace PPTRank
open scoped BigOperators

/-- The alleged vanishing hyperplane has no constant term at any zero,
and only first-factor normal-coordinate terms. Its literal polynomial
chart expression therefore belongs to the normal coordinate ideal. -/
theorem critical_local_affine_hyperplane_in_normal_coordinate_ideal
    {U K T : Type*} [Fintype K] [AddCommGroup U] [Module ℂ U]
    (ell : U→ₗ[ℂ] ℂ) (x : U) (hx : ell x=0) (a : K→U) :
    (MvPolynomial.C (ell x)+∑ k, MvPolynomial.X (Sum.inl k) * MvPolynomial.C (ell (a k))
      : MvPolynomial (K⊕T) ℂ) ∈
      Ideal.span (Set.range (fun k : K => MvPolynomial.X (R:=ℂ) (Sum.inl k))) := by
  rw [hx,map_zero,zero_add]
  apply Submodule.sum_mem
  intro k _
  rw [mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k,rfl⟩)

#print axioms critical_local_affine_hyperplane_in_normal_coordinate_ideal
end PPTRank
